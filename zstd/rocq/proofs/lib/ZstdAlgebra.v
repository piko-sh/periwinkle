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

From Stdlib Require Import ZArith Bool List PeanoNat Lia.
Import ListNotations.

Open Scope Z_scope.

(**
  [nth_map_seq] evaluates an in-bounds lookup in [map mapper (seq start_index
  length_count)].

  Takes [Element] ([Type]) which is the mapped element type.
  Takes [mapper] ([nat -> Element]) which produces each element from its index.
  Takes [start_index] ([nat]) which is the first sequence index.
  Takes [length_count] ([nat]) which is the sequence length.
  Takes [position] ([nat]) which selects the element to read.
  Takes [fallback] ([Element]) which is the default value for [nth].
*)
Local Lemma nth_map_seq :
  forall (Element : Type) (mapper : nat -> Element)
    (start_index length_count position : nat) (fallback : Element),
  (position < length_count)%nat ->
  nth position (map mapper (seq start_index length_count)) fallback =
    mapper (start_index + position)%nat.
Proof.
  intros Element mapper start_index length_count position fallback Hpos.
  rewrite nth_indep with (d' := mapper 0%nat)
    by (rewrite length_map, length_seq; exact Hpos).
  rewrite map_nth, seq_nth by exact Hpos.
  reflexivity.
Qed.

(**
  [nth_map_Z] evaluates an in-bounds lookup in [map mapper values] with default [0].

  Takes [mapper] ([Z -> Z]) which transforms each integer element.
  Takes [values] ([list Z]) which holds the source integers.
  Takes [position] ([nat]) which selects the element to read.
*)
Local Lemma nth_map_Z :
  forall (mapper : Z -> Z) (values : list Z) (position : nat),
  (position < length values)%nat ->
  nth position (map mapper values) 0 = mapper (nth position values 0).
Proof.
  intros mapper values position Hpos.
  rewrite nth_indep with (d' := mapper 0)
    by (rewrite length_map; exact Hpos).
  apply map_nth.
Qed.

(**
  [u8_mod] is the unsigned 8-bit modulus (2^8).
*)
Definition u8_mod : Z := 256.

(**
  [u16_mod] is the unsigned 16-bit modulus (2^16).
*)
Definition u16_mod : Z := 65536.

(**
  [u32_mod] is the unsigned 32-bit modulus (2^32).
*)
Definition u32_mod : Z := 4294967296.

(**
  [u64_mod] is the unsigned 64-bit modulus (2^64).
*)
Definition u64_mod : Z := 18446744073709551616.

(**
  [is_byte] holds when [byte_value] lies in the unsigned byte range [0, 256).

  Takes [byte_value] ([Z]) which is the integer byte value.
*)
Definition is_byte (byte_value : Z) : Prop := 0 <= byte_value < u8_mod.

(**
  [is_u16] holds when [word_value] lies in the unsigned 16-bit range [0, 65536).

  Takes [word_value] ([Z]) which is the integer 16-bit word value.
*)
Definition is_u16 (word_value : Z) : Prop := 0 <= word_value < u16_mod.

(**
  [is_u32] holds when [word_value] lies in the unsigned 32-bit range [0, 2^32).

  Takes [word_value] ([Z]) which is the integer 32-bit word value.
*)
Definition is_u32 (word_value : Z) : Prop := 0 <= word_value < u32_mod.

(**
  [wrap] reduces an integer modulo a positive [modulus].

  Takes [modulus] ([Z]) which is the wrapping modulus.
  Takes [value] ([Z]) which is the integer to reduce.
*)
Definition wrap (modulus value : Z) : Z := value mod modulus.

(**
  [u8] reduces an integer modulo 256.

  Takes [value] ([Z]) which is the integer to normalise.
*)
Definition u8 (value : Z) : Z := wrap u8_mod value.

(**
  [u16] reduces an integer modulo 65536.

  Takes [value] ([Z]) which is the integer to normalise.
*)
Definition u16 (value : Z) : Z := wrap u16_mod value.

(**
  [u32] reduces an integer modulo 2^32.

  Takes [value] ([Z]) which is the integer to normalise.
*)
Definition u32 (value : Z) : Z := wrap u32_mod value.

(**
  [wrap_bound] proves that [wrap modulus value] always stays in [0, modulus) for [0 <
  modulus].

  Takes [modulus] ([Z]) which is the positive wrapping modulus.
  Takes [value] ([Z]) which is the integer being reduced.
*)
Lemma wrap_bound : forall modulus value,
  0 < modulus ->
  0 <= wrap modulus value < modulus.
Proof.
  intros modulus value Hmod.
  unfold wrap.
  apply Z.mod_pos_bound.
  exact Hmod.
Qed.

(**
  [wrap_id] proves that [wrap modulus value = value] when [value] is already in [0,
  modulus).

  Takes [modulus] ([Z]) which is the wrapping modulus.
  Takes [value] ([Z]) which is already reduced.
*)
Lemma wrap_id : forall modulus value,
  0 <= value < modulus ->
  wrap modulus value = value.
Proof.
  intros modulus value Hval.
  unfold wrap.
  apply Z.mod_small.
  exact Hval.
Qed.

(**
  [wrap_add_sub] proves that wrapping addition inverts wrapping subtraction.

  Takes [modulus] ([Z]) which is the positive wrapping modulus.
  Takes [previous] ([Z]) which is the predecessor value.
  Takes [current] ([Z]) which is the current in-range value.
*)
Lemma wrap_add_sub : forall modulus previous current,
  0 < modulus ->
  0 <= current < modulus ->
  wrap modulus (previous + wrap modulus (current - previous)) = current.
Proof.
  intros modulus previous current Hmod Hcur.
  unfold wrap.
  rewrite Z.add_mod_idemp_r by lia.
  replace (previous + (current - previous)) with current by lia.
  apply Z.mod_small.
  exact Hcur.
Qed.

(**
  [wrap_sub_add] proves that wrapping subtraction inverts wrapping addition.

  Takes [modulus] ([Z]) which is the positive wrapping modulus.
  Takes [previous] ([Z]) which is the predecessor value.
  Takes [delta] ([Z]) which is the in-range wrapping difference.
*)
Lemma wrap_sub_add : forall modulus previous delta,
  0 < modulus ->
  0 <= delta < modulus ->
  wrap modulus (wrap modulus (previous + delta) - previous) = delta.
Proof.
  intros modulus previous delta Hmod Hdelta.
  unfold wrap.
  rewrite Zminus_mod_idemp_l.
  replace (previous + delta - previous) with delta by lia.
  apply Z.mod_small.
  exact Hdelta.
Qed.

(**
  [u8_bound] proves that [u8 value] is always a valid unsigned byte.

  Takes [value] ([Z]) which is normalised modulo 256.
*)
Lemma u8_bound : forall value, is_byte (u8 value).
Proof.
  intro value.
  unfold is_byte, u8, u8_mod.
  apply wrap_bound.
  lia.
Qed.

(**
  [u8_id] proves that [u8] is the identity on valid bytes.

  Takes [byte_value] ([Z]) which lies in [0, 256).
*)
Lemma u8_id : forall byte_value, is_byte byte_value -> u8 byte_value = byte_value.
Proof.
  intros byte_value Hbyte.
  unfold u8.
  apply wrap_id.
  exact Hbyte.
Qed.

(**
  [u8_add_sub] specialises [wrap_add_sub] to unsigned bytes.

  Takes [previous] ([Z]) which is the previous byte value.
  Takes [current] ([Z]) which is the current valid byte.
*)
Lemma u8_add_sub : forall previous current,
  is_byte current ->
  u8 (previous + u8 (current - previous)) = current.
Proof.
  intros previous current Hcur.
  unfold u8, is_byte, u8_mod in *.
  apply wrap_add_sub; lia.
Qed.

(**
  [u8_sub_add] specialises [wrap_sub_add] to unsigned bytes.

  Takes [previous] ([Z]) which is the previous byte value.
  Takes [delta] ([Z]) which is the valid byte difference.
*)
Lemma u8_sub_add : forall previous delta,
  is_byte delta ->
  u8 (u8 (previous + delta) - previous) = delta.
Proof.
  intros previous delta Hdelta.
  unfold u8, is_byte, u8_mod in *.
  apply wrap_sub_add; lia.
Qed.

(**
  [delta_encode_mod_from] encodes a list of modular values as wrapping differences from
  a running predecessor [previous].

  Takes [modulus] ([Z]) which is the wrapping modulus.
  Takes [previous] ([Z]) which is the previous raw value.
  Takes [values] ([list Z]) which holds the remaining raw values.
*)
Fixpoint delta_encode_mod_from (modulus previous : Z) (values : list Z) : list Z :=
  match values with
  | [] => []
  | head :: rest =>
      wrap modulus (head - previous) :: delta_encode_mod_from modulus head rest
  end.

(**
  [delta_decode_mod_from] restores a list of modular values from wrapping differences
  starting at accumulator [previous].

  Takes [modulus] ([Z]) which is the wrapping modulus.
  Takes [previous] ([Z]) which is the previous reconstructed value.
  Takes [deltas] ([list Z]) which holds the remaining delta values.
*)
Fixpoint delta_decode_mod_from (modulus previous : Z) (deltas : list Z) : list Z :=
  match deltas with
  | [] => []
  | delta :: rest =>
      let current := wrap modulus (previous + delta) in
      current :: delta_decode_mod_from modulus current rest
  end.

(**
  [delta_encode_mod_length] proves that modular delta encoding preserves length.

  Takes [modulus] ([Z]) which is the wrapping modulus.
  Takes [previous] ([Z]) which is the initial predecessor.
  Takes [values] ([list Z]) which holds the raw values.
*)
Lemma delta_encode_mod_length : forall modulus previous values,
  length (delta_encode_mod_from modulus previous values) = length values.
Proof.
  intros modulus previous values.
  revert previous.
  induction values as [| head rest IH]; intro previous.
  - reflexivity.
  - simpl.
    rewrite IH.
    reflexivity.
Qed.

(**
  [delta_decode_mod_length] proves that modular delta decoding preserves length.

  Takes [modulus] ([Z]) which is the wrapping modulus.
  Takes [previous] ([Z]) which is the initial accumulator.
  Takes [deltas] ([list Z]) which holds the delta values.
*)
Lemma delta_decode_mod_length : forall modulus previous deltas,
  length (delta_decode_mod_from modulus previous deltas) = length deltas.
Proof.
  intros modulus previous deltas.
  revert previous.
  induction deltas as [| delta rest IH]; intro previous.
  - reflexivity.
  - simpl.
    rewrite IH.
    reflexivity.
Qed.

(**
  [delta_encode_mod_range] proves every encoded element lies in [0, modulus).

  Takes [modulus] ([Z]) which is the positive wrapping modulus.
  Takes [previous] ([Z]) which is the initial predecessor.
  Takes [values] ([list Z]) which holds the raw values.
*)
Lemma delta_encode_mod_range : forall modulus previous values,
  0 < modulus ->
  Forall (fun element => 0 <= element < modulus)
    (delta_encode_mod_from modulus previous values).
Proof.
  intros modulus previous values Hmod.
  revert previous.
  induction values as [| head rest IH]; intro previous.
  - constructor.
  - simpl.
    constructor.
    + apply wrap_bound.
      exact Hmod.
    + apply IH.
Qed.

(**
  [delta_decode_mod_range] proves every decoded element lies in [0, modulus).

  Takes [modulus] ([Z]) which is the positive wrapping modulus.
  Takes [previous] ([Z]) which is the initial accumulator.
  Takes [deltas] ([list Z]) which holds the delta values.
*)
Lemma delta_decode_mod_range : forall modulus previous deltas,
  0 < modulus ->
  Forall (fun element => 0 <= element < modulus)
    (delta_decode_mod_from modulus previous deltas).
Proof.
  intros modulus previous deltas Hmod.
  revert previous.
  induction deltas as [| delta rest IH]; intro previous.
  - constructor.
  - simpl.
    constructor.
    + apply wrap_bound.
      exact Hmod.
    + apply IH.
Qed.

(**
  [delta_decode_encode_mod] proves that modular delta decode is a left inverse of
  modular delta encode for any starting predecessor.

  Takes [modulus] ([Z]) which is the positive wrapping modulus.
  Takes [previous] ([Z]) which is the initial predecessor.
  Takes [values] ([list Z]) which holds the in-range raw values.
*)
Lemma delta_decode_encode_mod : forall modulus previous values,
  0 < modulus ->
  Forall (fun element => 0 <= element < modulus) values ->
  delta_decode_mod_from modulus previous
    (delta_encode_mod_from modulus previous values) = values.
Proof.
  intros modulus previous values Hmod Hvalues.
  revert previous.
  induction Hvalues as [| head rest Hhead Hrest IH]; intro previous.
  - reflexivity.
  - simpl.
    rewrite wrap_add_sub by assumption.
    f_equal.
    apply IH.
Qed.

(**
  [delta_encode_decode_mod] proves that modular delta encode is a left inverse of
  modular delta decode for any starting predecessor.

  Takes [modulus] ([Z]) which is the positive wrapping modulus.
  Takes [previous] ([Z]) which is the initial accumulator.
  Takes [deltas] ([list Z]) which holds the in-range delta values.
*)
Lemma delta_encode_decode_mod : forall modulus previous deltas,
  0 < modulus ->
  Forall (fun delta => 0 <= delta < modulus) deltas ->
  delta_encode_mod_from modulus previous
    (delta_decode_mod_from modulus previous deltas) = deltas.
Proof.
  intros modulus previous deltas Hmod Hdeltas.
  revert previous.
  induction Hdeltas as [| delta rest Hdelta Hrest IH]; intro previous.
  - reflexivity.
  - simpl.
    rewrite wrap_sub_add by assumption.
    f_equal.
    apply IH.
Qed.

(**
  [delta_encode] applies wrapping byte delta encoding to a byte column.

  Takes [bytes] ([list Z]) which holds the raw column bytes in row order.
*)
Definition delta_encode (bytes : list Z) : list Z :=
  delta_encode_mod_from u8_mod 0 bytes.

(**
  [delta_decode] restores a byte column via wrapping byte prefix sums.

  Takes [deltas] ([list Z]) which holds the delta-encoded column bytes.
*)
Definition delta_decode (deltas : list Z) : list Z :=
  delta_decode_mod_from u8_mod 0 deltas.

(**
  [delta_encode_length] proves [delta_encode] preserves column length.

  Takes [bytes] ([list Z]) which holds the raw column bytes.
*)
Lemma delta_encode_length : forall bytes,
  length (delta_encode bytes) = length bytes.
Proof.
  intro bytes.
  unfold delta_encode.
  apply delta_encode_mod_length.
Qed.

(**
  [delta_decode_length] proves [delta_decode] preserves column length.

  Takes [deltas] ([list Z]) which holds the delta-encoded column bytes.
*)
Lemma delta_decode_length : forall deltas,
  length (delta_decode deltas) = length deltas.
Proof.
  intro deltas.
  unfold delta_decode.
  apply delta_decode_mod_length.
Qed.

(**
  [delta_encode_bytes] proves [delta_encode] outputs valid bytes.

  Takes [bytes] ([list Z]) which holds the raw column bytes.
*)
Lemma delta_encode_bytes : forall bytes,
  Forall is_byte (delta_encode bytes).
Proof.
  intro bytes.
  unfold delta_encode, is_byte, u8_mod.
  apply delta_encode_mod_range.
  lia.
Qed.

(**
  [delta_decode_bytes] proves [delta_decode] outputs valid bytes.

  Takes [deltas] ([list Z]) which holds the delta-encoded column bytes.
*)
Lemma delta_decode_bytes : forall deltas,
  Forall is_byte (delta_decode deltas).
Proof.
  intro deltas.
  unfold delta_decode, is_byte, u8_mod.
  apply delta_decode_mod_range.
  lia.
Qed.

(**
  [delta_decode_encode] proves exact round-trip invertibility: [delta_decode
  (delta_encode bytes) = bytes] for all byte lists.

  Takes [bytes] ([list Z]) which holds the valid input bytes.
*)
Theorem delta_decode_encode : forall bytes,
  Forall is_byte bytes ->
  delta_decode (delta_encode bytes) = bytes.
Proof.
  intros bytes Hbytes.
  unfold delta_decode, delta_encode, is_byte, u8_mod in *.
  apply delta_decode_encode_mod; [lia | exact Hbytes].
Qed.

(**
  [delta_encode_decode] proves exact reverse invertibility: [delta_encode (delta_decode
  deltas) = deltas] for all byte lists.

  Takes [deltas] ([list Z]) which holds the valid delta bytes.
*)
Theorem delta_encode_decode : forall deltas,
  Forall is_byte deltas ->
  delta_encode (delta_decode deltas) = deltas.
Proof.
  intros deltas Hdeltas.
  unfold delta_decode, delta_encode, is_byte, u8_mod in *.
  apply delta_encode_decode_mod; [lia | exact Hdeltas].
Qed.

(**
  [delta_encode_mod_from_nth] gives the exact index formula for modular delta encoding,
  matching the in-place descending loop in [deltaEncodeBytesGo].

  Takes [modulus] ([Z]) which is the wrapping modulus.
  Takes [previous] ([Z]) which is the initial predecessor.
  Takes [values] ([list Z]) which holds the raw values.
  Takes [index] ([nat]) which selects the output position.
*)
Lemma delta_encode_mod_from_nth : forall modulus previous values index,
  (index < length values)%nat ->
  nth index (delta_encode_mod_from modulus previous values) 0 =
  wrap modulus
    (nth index values 0 -
      match index with
      | 0%nat => previous
      | S prior => nth prior values 0
      end).
Proof.
  intros modulus previous values.
  revert previous.
  induction values as [| head rest IH]; intros previous index Hindex.
  - simpl in Hindex.
    lia.
  - destruct index as [| prior].
    + reflexivity.
    + simpl in Hindex.
      simpl.
      rewrite IH by lia.
      destruct prior as [| earlier]; reflexivity.
Qed.

(**
  [delta_encode_nth] gives the index formula for [delta_encode].

  Takes [bytes] ([list Z]) which holds the raw bytes.
  Takes [index] ([nat]) which selects the output position.
*)
Theorem delta_encode_nth : forall bytes index,
  (index < length bytes)%nat ->
  nth index (delta_encode bytes) 0 =
  if (index =? 0)%nat
  then u8 (nth 0 bytes 0)
  else u8 (nth index bytes 0 - nth (index - 1) bytes 0).
Proof.
  intros bytes index Hindex.
  unfold delta_encode, u8.
  rewrite delta_encode_mod_from_nth by exact Hindex.
  destruct index as [| prior].
  - simpl.
    rewrite Z.sub_0_r.
    reflexivity.
  - simpl.
    rewrite Nat.sub_0_r.
    reflexivity.
Qed.

(**
  [delta_decode_mod_from_nth] gives the recurrence satisfied by every index of
  [delta_decode_mod_from], matching the ascending loop in [deltaDecodeBytesGo].

  Takes [modulus] ([Z]) which is the wrapping modulus.
  Takes [previous] ([Z]) which is the initial accumulator.
  Takes [deltas] ([list Z]) which holds the delta values.
  Takes [index] ([nat]) which selects the output position.
*)
Lemma delta_decode_mod_from_nth : forall modulus previous deltas index,
  (index < length deltas)%nat ->
  nth index (delta_decode_mod_from modulus previous deltas) 0 =
  wrap modulus
    ((match index with
      | 0%nat => previous
      | S prior => nth prior (delta_decode_mod_from modulus previous deltas) 0
      end) + nth index deltas 0).
Proof.
  intros modulus previous deltas.
  revert previous.
  induction deltas as [| delta rest IH]; intros previous index Hindex.
  - simpl in Hindex.
    lia.
  - destruct index as [| prior].
    + reflexivity.
    + simpl in Hindex.
      simpl.
      rewrite IH by lia.
      destruct prior as [| earlier]; reflexivity.
Qed.

(**
  [delta_decode_nth] gives the index recurrence for [delta_decode].

  Takes [deltas] ([list Z]) which holds the delta bytes.
  Takes [index] ([nat]) which selects the output position.
*)
Theorem delta_decode_nth : forall deltas index,
  (index < length deltas)%nat ->
  nth index (delta_decode deltas) 0 =
  if (index =? 0)%nat
  then u8 (nth 0 deltas 0)
  else u8 (nth (index - 1) (delta_decode deltas) 0 + nth index deltas 0).
Proof.
  intros deltas index Hindex.
  unfold delta_decode, u8.
  rewrite delta_decode_mod_from_nth by exact Hindex.
  destruct index as [| prior].
  - simpl.
    reflexivity.
  - simpl.
    rewrite Nat.sub_0_r.
    reflexivity.
Qed.

(**
  [mask_bit] tests bit [column] in the packed column delta bitmask [mask], matching
  [mask[column/8] & (1 << (column & 7)) != 0] in [zstd/shuffle.go].

  Takes [mask] ([list Z]) which holds the bitmask bytes.
  Takes [column] ([nat]) which selects the zero-based column index.
*)
Definition mask_bit (mask : list Z) (column : nat) : bool :=
  Z.testbit (nth (column / 8) mask 0) (Z.of_nat (column mod 8)).

(**
  [delta_mask_bytes] computes [ceil(stride / 8)], matching [deltaMaskBytes].

  Takes [stride] ([nat]) which counts the columns in the transposed matrix.
*)
Definition delta_mask_bytes (stride : nat) : nat :=
  ((stride + 7) / 8)%nat.

(**
  [mask_byte_in_bounds] proves that every column index below [stride] indexes a byte
  strictly inside the [delta_mask_bytes stride]-byte mask.

  Takes [stride] ([nat]) which counts the total columns.
  Takes [column] ([nat]) which is the zero-based column index.
*)
Lemma mask_byte_in_bounds : forall stride column,
  (column < stride)%nat ->
  (column / 8 < delta_mask_bytes stride)%nat.
Proof.
  intros stride column Hcol.
  unfold delta_mask_bytes.
  assert (Hdiv : (column / 8 <= (stride - 1) / 8)%nat).
  { apply Nat.Div0.div_le_mono. lia. }
  assert (Hstep : ((stride + 7) / 8 = S ((stride - 1) / 8))%nat).
  {
    replace (stride + 7)%nat with ((stride - 1) + 1 * 8)%nat by lia.
    rewrite Nat.div_add by lia.
    lia.
  }
  lia.
Qed.

(**
  [apply_adaptive_delta_at] selectively delta-encodes columns marked in [mask] starting
  at column index [column_index].

  Takes [mask] ([list Z]) which holds the arbitrary column bitmask.
  Takes [column_index] ([nat]) which is the index of the head of [columns].
  Takes [columns] ([list (list Z)]) which holds the remaining column byte lists.
*)
Fixpoint apply_adaptive_delta_at (mask : list Z) (column_index : nat)
    (columns : list (list Z)) : list (list Z) :=
  match columns with
  | [] => []
  | column_bytes :: rest =>
      (if mask_bit mask column_index
       then delta_encode column_bytes
       else column_bytes)
      :: apply_adaptive_delta_at mask (S column_index) rest
  end.

(**
  [undo_column_deltas_at] selectively delta-decodes columns marked in [mask] starting at
  column index [column_index].

  Takes [mask] ([list Z]) which holds the arbitrary column bitmask.
  Takes [column_index] ([nat]) which is the index of the head of [columns].
  Takes [columns] ([list (list Z)]) which holds the remaining column byte lists.
*)
Fixpoint undo_column_deltas_at (mask : list Z) (column_index : nat)
    (columns : list (list Z)) : list (list Z) :=
  match columns with
  | [] => []
  | column_bytes :: rest =>
      (if mask_bit mask column_index
       then delta_decode column_bytes
       else column_bytes)
      :: undo_column_deltas_at mask (S column_index) rest
  end.

(**
  [apply_adaptive_delta] applies adaptive delta encoding across all columns of [matrix]
  under an arbitrary bitmask [mask].

  Takes [mask] ([list Z]) which selects which columns to delta-encode.
  Takes [matrix] ([list (list Z)]) which holds the transposed matrix as columns.
*)
Definition apply_adaptive_delta (mask : list Z) (matrix : list (list Z))
    : list (list Z) :=
  apply_adaptive_delta_at mask 0 matrix.

(**
  [undo_column_deltas] restores delta-encoded columns of [matrix] under bitmask [mask].

  Takes [mask] ([list Z]) which selects which columns to delta-decode.
  Takes [matrix] ([list (list Z)]) which holds the encoded columns.
*)
Definition undo_column_deltas (mask : list Z) (matrix : list (list Z))
    : list (list Z) :=
  undo_column_deltas_at mask 0 matrix.

(**
  [undo_apply_adaptive_delta_at] proves column-wise round-trip invertibility from any
  starting column index.

  Takes [mask] ([list Z]) which holds the arbitrary column bitmask.
  Takes [column_index] ([nat]) which is the starting column index.
  Takes [columns] ([list (list Z)]) which holds the column byte lists.
*)
Lemma undo_apply_adaptive_delta_at : forall mask column_index columns,
  Forall (Forall is_byte) columns ->
  undo_column_deltas_at mask column_index
    (apply_adaptive_delta_at mask column_index columns) = columns.
Proof.
  intros mask column_index columns Hcols.
  revert column_index.
  induction Hcols as [| column_bytes rest Hcol Hrest IH]; intro column_index.
  - reflexivity.
  - simpl.
    f_equal.
    + destruct (mask_bit mask column_index).
      * apply delta_decode_encode.
        exact Hcol.
      * reflexivity.
    + apply IH.
Qed.

(**
  [apply_undo_column_deltas_at] proves reverse column-wise invertibility from any
  starting column index.

  Takes [mask] ([list Z]) which holds the arbitrary column bitmask.
  Takes [column_index] ([nat]) which is the starting column index.
  Takes [columns] ([list (list Z)]) which holds the column byte lists.
*)
Lemma apply_undo_column_deltas_at : forall mask column_index columns,
  Forall (Forall is_byte) columns ->
  apply_adaptive_delta_at mask column_index
    (undo_column_deltas_at mask column_index columns) = columns.
Proof.
  intros mask column_index columns Hcols.
  revert column_index.
  induction Hcols as [| column_bytes rest Hcol Hrest IH]; intro column_index.
  - reflexivity.
  - simpl.
    f_equal.
    + destruct (mask_bit mask column_index).
      * apply delta_encode_decode.
        exact Hcol.
      * reflexivity.
    + apply IH.
Qed.

(**
  [undo_apply_adaptive_delta] proves exact round-trip invertibility of adaptive column
  delta encoding under any arbitrary column bitmask [mask].

  Takes [mask] ([list Z]) which holds the arbitrary column bitmask.
  Takes [matrix] ([list (list Z)]) which holds the transposed matrix columns.
*)
Theorem undo_apply_adaptive_delta : forall mask matrix,
  Forall (Forall is_byte) matrix ->
  undo_column_deltas mask (apply_adaptive_delta mask matrix) = matrix.
Proof.
  intros mask matrix Hmat.
  unfold undo_column_deltas, apply_adaptive_delta.
  apply undo_apply_adaptive_delta_at.
  exact Hmat.
Qed.

(**
  [apply_undo_column_deltas] proves exact reverse invertibility of adaptive column delta
  encoding under any arbitrary column bitmask [mask].

  Takes [mask] ([list Z]) which holds the arbitrary column bitmask.
  Takes [matrix] ([list (list Z)]) which holds the encoded matrix columns.
*)
Theorem apply_undo_column_deltas : forall mask matrix,
  Forall (Forall is_byte) matrix ->
  apply_adaptive_delta mask (undo_column_deltas mask matrix) = matrix.
Proof.
  intros mask matrix Hmat.
  unfold undo_column_deltas, apply_adaptive_delta.
  apply apply_undo_column_deltas_at.
  exact Hmat.
Qed.

(**
  [undo_column_deltas_allzero] proves that an all-zero bitmask makes
  [undo_column_deltas_at] an exact no-op, justifying the [wire.AllZero(mask)] fast path
  in [restoreTransposedDeltaSection].

  Takes [mask] ([list Z]) which holds only zero bytes.
  Takes [column_index] ([nat]) which is the starting column index.
  Takes [columns] ([list (list Z)]) which holds the matrix columns.
*)
Theorem undo_column_deltas_allzero : forall mask column_index columns,
  Forall (fun byte_value => byte_value = 0) mask ->
  undo_column_deltas_at mask column_index columns = columns.
Proof.
  intros mask column_index columns Hzero.
  assert (Hbit : forall target_col, mask_bit mask target_col = false).
  {
    intro target_col.
    unfold mask_bit.
    assert (Hnth : nth (target_col / 8) mask 0 = 0).
    {
      destruct (Nat.lt_ge_cases (target_col / 8) (length mask)) as [Hlt | Hge].
      - rewrite Forall_forall in Hzero.
        apply Hzero.
        apply nth_In.
        exact Hlt.
      - apply nth_overflow.
        exact Hge.
    }
    rewrite Hnth.
    apply Z.bits_0.
  }
  revert column_index.
  induction columns as [| column_bytes rest IH]; intro column_index.
  - reflexivity.
  - simpl.
    rewrite Hbit.
    f_equal.
    apply IH.
Qed.

(**
  [transpose_flat] transposes a row-major byte [matrix] of dimensions [rows x columns]
  into a column-major flat list of length [rows * columns].

  Takes [matrix] ([list Z]) which holds the row-major bytes.
  Takes [rows] ([nat]) which counts the input rows.
  Takes [columns] ([nat]) which counts the input columns.
*)
Definition transpose_flat (matrix : list Z) (rows columns : nat) : list Z :=
  match rows with
  | 0%nat => []
  | S _ =>
      map
        (fun position =>
          let column := (position / rows)%nat in
          let row := (position mod rows)%nat in
          nth (row * columns + column)%nat matrix 0)
        (seq 0 (columns * rows))
  end.

(**
  [transpose_flat_length] proves that [transpose_flat] outputs [rows * columns] bytes.

  Takes [matrix] ([list Z]) which holds the row-major bytes.
  Takes [rows] ([nat]) which counts the input rows.
  Takes [columns] ([nat]) which counts the input columns.
*)
Lemma transpose_flat_length : forall matrix rows columns,
  length (transpose_flat matrix rows columns) = (rows * columns)%nat.
Proof.
  intros matrix rows columns.
  destruct rows as [| rows_pred].
  - reflexivity.
  - unfold transpose_flat.
    rewrite length_map, length_seq.
    lia.
Qed.

(**
  [transpose_flat_nth] proves that entry [(column, row)] in the transposed matrix equals
  entry [(row, column)] in the input matrix.

  Takes [matrix] ([list Z]) which holds the row-major bytes.
  Takes [rows] ([nat]) which counts the input rows.
  Takes [columns] ([nat]) which counts the input columns.
  Takes [row] ([nat]) which selects the input row coordinate.
  Takes [column] ([nat]) which selects the input column coordinate.
*)
Lemma transpose_flat_nth : forall matrix rows columns row column,
  (row < rows)%nat ->
  (column < columns)%nat ->
  nth (column * rows + row)%nat (transpose_flat matrix rows columns) 0 =
  nth (row * columns + column)%nat matrix 0.
Proof.
  intros matrix rows columns row column Hrow Hcol.
  destruct rows as [| rows_pred]; [lia |].
  unfold transpose_flat.
  assert (Hindex : (column * S rows_pred + row < columns * S rows_pred)%nat) by nia.
  rewrite nth_map_seq by exact Hindex.
  rewrite Nat.add_0_l.
  rewrite Nat.add_comm with (n := (column * S rows_pred)%nat) (m := row).
  rewrite Nat.div_add by lia.
  rewrite Nat.div_small by exact Hrow.
  rewrite Nat.Div0.mod_add.
  rewrite Nat.mod_small by exact Hrow.
  rewrite Nat.add_0_l.
  reflexivity.
Qed.

(**
  [transpose_flat_involutive] proves that portable byte-matrix transposition is an exact
  involution: [transpose_flat (transpose_flat matrix rows columns) columns rows =
  matrix].

  Takes [matrix] ([list Z]) which holds the row-major bytes.
  Takes [rows] ([nat]) which counts the input rows.
  Takes [columns] ([nat]) which counts the input columns.
*)
Theorem transpose_flat_involutive : forall matrix rows columns,
  length matrix = (rows * columns)%nat ->
  transpose_flat (transpose_flat matrix rows columns) columns rows = matrix.
Proof.
  intros matrix rows columns Hlength.
  destruct rows as [| rows_pred].
  - simpl in Hlength.
    apply length_zero_iff_nil in Hlength.
    subst matrix.
    destruct columns; reflexivity.
  - destruct columns as [| columns_pred].
    + rewrite Nat.mul_0_r in Hlength.
      apply length_zero_iff_nil in Hlength.
      subst matrix.
      reflexivity.
    + apply nth_ext with (d := 0) (d' := 0).
      * rewrite transpose_flat_length.
        lia.
      * intros position Hpos.
        rewrite transpose_flat_length in Hpos.
        set (row := (position / S columns_pred)%nat).
        set (column := (position mod S columns_pred)%nat).
        assert (Hcol : (column < S columns_pred)%nat).
        { apply Nat.mod_upper_bound. lia. }
        assert (Hpos_eq : position = (row * S columns_pred + column)%nat).
        {
          unfold row, column.
          rewrite Nat.mul_comm.
          apply Nat.div_mod.
          lia.
        }
        assert (Hrow : (row < S rows_pred)%nat) by nia.
        rewrite Hpos_eq.
        rewrite transpose_flat_nth by assumption.
        rewrite transpose_flat_nth by assumption.
        reflexivity.
Qed.

(**
  [simd_region] tags the six disjoint subregions executed by [transposeSIMD] on amd64
  (16x16 AVX2 tiles, 16x8 AVX2 strip, 8x16 AVX2 strip, 8x8 word corner tile, right tail
  strip, and bottom tail strip).
*)
Inductive simd_region : Type :=
  (**
    [RegTile16x16] covers full 16x16 SIMD tiles.
  *)
  | RegTile16x16
  (**
    [RegStrip16x8] covers the 16-row by 8-column strip east of full 16x16 tiles.
  *)
  | RegStrip16x8
  (**
    [RegStrip8x16] covers the 8-row by 16-column strip south of full 16x16 tiles.
  *)
  | RegStrip8x16
  (**
    [RegCorner8x8] covers the remaining 8x8 word-transposed corner tile.
  *)
  | RegCorner8x8
  (**
    [RegTailRight] covers columns at or past the 8-column boundary for top rows.
  *)
  | RegTailRight
  (**
    [RegTailBottom] covers all columns in rows at or past the 8-row boundary.
  *)
  | RegTailBottom.

(**
  [align_down] rounds [dimension] down to a multiple of [tile_width].

  Takes [dimension] ([nat]) which is the matrix axis size.
  Takes [tile_width] ([nat]) which is the tile width.
*)
Definition align_down (dimension tile_width : nat) : nat :=
  (dimension - dimension mod tile_width)%nat.

(**
  [align_down_le] proves that [align_down dimension tile_width <= dimension].

  Takes [dimension] ([nat]) which is the matrix axis size.
  Takes [tile_width] ([nat]) which is the tile width.
*)
Lemma align_down_le : forall dimension tile_width,
  (align_down dimension tile_width <= dimension)%nat.
Proof.
  intros dimension tile_width.
  unfold align_down.
  lia.
Qed.

(**
  [align_down_16_le_8] proves that [align_down dimension 16 <= align_down dimension 8].

  Takes [dimension] ([nat]) which is the matrix axis size.
*)
Lemma align_down_16_le_8 : forall dimension,
  (align_down dimension 16 <= align_down dimension 8)%nat.
Proof.
  intro dimension.
  unfold align_down.
  assert (H16 : (dimension = 16 * (dimension / 16) + dimension mod 16)%nat)
    by (apply Nat.div_mod; lia).
  assert (H8 : (dimension = 8 * (dimension / 8) + dimension mod 8)%nat)
    by (apply Nat.div_mod; lia).
  assert (Hm16 : (dimension mod 16 < 16)%nat)
    by (apply Nat.mod_upper_bound; lia).
  assert (Hm8 : (dimension mod 8 < 8)%nat)
    by (apply Nat.mod_upper_bound; lia).
  assert (Hq : (2 * (dimension / 16) <= dimension / 8)%nat) by lia.
  lia.
Qed.

(**
  [in_simd_region] characterises the exact coordinate set of each of the six regions in
  [transposeSIMD].

  Takes [region] ([simd_region]) which names the tile or tail region.
  Takes [rows] ([nat]) which counts total matrix rows.
  Takes [columns] ([nat]) which counts total matrix columns.
  Takes [row] ([nat]) which is the zero-based row coordinate.
  Takes [column] ([nat]) which is the zero-based column coordinate.
*)
Definition in_simd_region (region : simd_region)
    (rows columns row column : nat) : Prop :=
  let rows16 := align_down rows 16 in
  let columns16 := align_down columns 16 in
  let rows8 := align_down rows 8 in
  let columns8 := align_down columns 8 in
  match region with
  | RegTile16x16 => (row < rows16 /\ column < columns16)%nat
  | RegStrip16x8 => (row < rows16 /\ columns16 <= column < columns8)%nat
  | RegStrip8x16 => (rows16 <= row < rows8 /\ column < columns16)%nat
  | RegCorner8x8 => (rows16 <= row < rows8 /\ columns16 <= column < columns8)%nat
  | RegTailRight => (row < rows8 /\ columns8 <= column < columns)%nat
  | RegTailBottom => (rows8 <= row < rows /\ column < columns)%nat
  end.

(**
  [classify_simd_region] maps any valid coordinate [(row, column)] to its unique
  [simd_region].

  Takes [rows] ([nat]) which counts total matrix rows.
  Takes [columns] ([nat]) which counts total matrix columns.
  Takes [row] ([nat]) which is the zero-based row coordinate.
  Takes [column] ([nat]) which is the zero-based column coordinate.
*)
Definition classify_simd_region (rows columns row column : nat) : simd_region :=
  let rows16 := align_down rows 16 in
  let columns16 := align_down columns 16 in
  let rows8 := align_down rows 8 in
  let columns8 := align_down columns 8 in
  if (row <? rows8)%nat then
    if (column <? columns8)%nat then
      if (row <? rows16)%nat then
        if (column <? columns16)%nat then RegTile16x16 else RegStrip16x8
      else
        if (column <? columns16)%nat then RegStrip8x16 else RegCorner8x8
    else RegTailRight
  else RegTailBottom.

(**
  [simd_tile_partition_exact] proves that the six SIMD/tail regions cover every matrix
  coordinate [(row, column)] with [row < rows] and [column < columns] exactly once.

  Takes [rows] ([nat]) which counts total matrix rows.
  Takes [columns] ([nat]) which counts total matrix columns.
  Takes [row] ([nat]) which is the zero-based row coordinate.
  Takes [column] ([nat]) which is the zero-based column coordinate.
*)
Theorem simd_tile_partition_exact : forall rows columns row column,
  (row < rows)%nat ->
  (column < columns)%nat ->
  in_simd_region (classify_simd_region rows columns row column)
    rows columns row column /\
  (forall region, in_simd_region region rows columns row column ->
    region = classify_simd_region rows columns row column).
Proof.
  intros rows columns row column Hrow Hcol.
  pose proof (align_down_16_le_8 rows) as Hrows168.
  pose proof (align_down_16_le_8 columns) as Hcols168.
  pose proof (align_down_le rows 8) as Hrows8.
  pose proof (align_down_le columns 8) as Hcols8.
  unfold classify_simd_region, in_simd_region.
  destruct (Nat.ltb_spec row (align_down rows 8)) as [Hlt_r8 | Hge_r8];
  destruct (Nat.ltb_spec column (align_down columns 8)) as [Hlt_c8 | Hge_c8];
  destruct (Nat.ltb_spec row (align_down rows 16)) as [Hlt_r16 | Hge_r16];
  destruct (Nat.ltb_spec column (align_down columns 16)) as [Hlt_c16 | Hge_c16];
  split; try lia;
  intros region Hreg; destruct region; try reflexivity; lia.
Qed.

(**
  [portable_region] tags the three disjoint subregions executed by portable
  [transposeTiles] (8x8 word tiles, right tail strip, and bottom tail strip).
*)
Inductive portable_region : Type :=
  (**
    [PortTile8x8] covers full 8x8 word-transposed tiles.
  *)
  | PortTile8x8
  (**
    [PortTailRight] covers columns at or past the 8-column boundary for top rows.
  *)
  | PortTailRight
  (**
    [PortTailBottom] covers all columns in rows at or past the 8-row boundary.
  *)
  | PortTailBottom.

(**
  [in_portable_region] characterises each region of [transposeTiles].

  Takes [region] ([portable_region]) which names the tile or tail region.
  Takes [rows] ([nat]) which counts total matrix rows.
  Takes [columns] ([nat]) which counts total matrix columns.
  Takes [row] ([nat]) which is the zero-based row coordinate.
  Takes [column] ([nat]) which is the zero-based column coordinate.
*)
Definition in_portable_region (region : portable_region)
    (rows columns row column : nat) : Prop :=
  let rows8 := align_down rows 8 in
  let columns8 := align_down columns 8 in
  match region with
  | PortTile8x8 => (row < rows8 /\ column < columns8)%nat
  | PortTailRight => (row < rows8 /\ columns8 <= column < columns)%nat
  | PortTailBottom => (rows8 <= row < rows /\ column < columns)%nat
  end.

(**
  [classify_portable_region] assigns every valid coordinate [(row, column)] to its
  unique portable region.

  Takes [rows] ([nat]) which counts total matrix rows.
  Takes [columns] ([nat]) which counts total matrix columns.
  Takes [row] ([nat]) which is the zero-based row coordinate.
  Takes [column] ([nat]) which is the zero-based column coordinate.
*)
Definition classify_portable_region (rows columns row column : nat)
    : portable_region :=
  if (row <? align_down rows 8)%nat then
    if (column <? align_down columns 8)%nat then PortTile8x8 else PortTailRight
  else PortTailBottom.

(**
  [portable_tile_partition_exact] proves that portable 8x8 tiles plus [transposeTail]
  cover every coordinate [(row, column)] exactly once.

  Takes [rows] ([nat]) which counts total matrix rows.
  Takes [columns] ([nat]) which counts total matrix columns.
  Takes [row] ([nat]) which is the zero-based row coordinate.
  Takes [column] ([nat]) which is the zero-based column coordinate.
*)
Theorem portable_tile_partition_exact : forall rows columns row column,
  (row < rows)%nat ->
  (column < columns)%nat ->
  in_portable_region (classify_portable_region rows columns row column)
    rows columns row column /\
  (forall region, in_portable_region region rows columns row column ->
    region = classify_portable_region rows columns row column).
Proof.
  intros rows columns row column Hrow Hcol.
  unfold classify_portable_region, in_portable_region.
  destruct (Nat.ltb_spec row (align_down rows 8)) as [Hlt_r8 | Hge_r8];
  destruct (Nat.ltb_spec column (align_down columns 8)) as [Hlt_c8 | Hge_c8];
  split; try lia;
  intros region Hreg; destruct region; try reflexivity; lia.
Qed.

(**
  [split_pair_transpose_involutive] proves that [splitPair] ([columns = 2]) and
  [transposePair] ([rows = 2]) are exact mutual inverses as instances of
  [transpose_flat].

  Takes [matrix] ([list Z]) which holds the paired bytes.
  Takes [count] ([nat]) which counts the 2-byte pairs.
*)
Theorem split_pair_transpose_involutive : forall matrix count,
  length matrix = (count * 2)%nat ->
  transpose_flat (transpose_flat matrix count 2) 2 count = matrix.
Proof.
  intros matrix count Hlength.
  apply transpose_flat_involutive.
  exact Hlength.
Qed.

(**
  [split_four_transpose_involutive] proves that [splitFour] ([columns = 4]) and
  [transposeFour] ([rows = 4]) are exact mutual inverses as instances of
  [transpose_flat].

  Takes [matrix] ([list Z]) which holds the quadrupled bytes.
  Takes [count] ([nat]) which counts the 4-byte quads.
*)
Theorem split_four_transpose_involutive : forall matrix count,
  length matrix = (count * 4)%nat ->
  transpose_flat (transpose_flat matrix count 4) 4 count = matrix.
Proof.
  intros matrix count Hlength.
  apply transpose_flat_involutive.
  exact Hlength.
Qed.

(**
  [le16_decode] decodes two little-endian bytes into a 16-bit integer.

  Takes [low_byte] ([Z]) which is the least-significant byte.
  Takes [high_byte] ([Z]) which is the most-significant byte.
*)
Definition le16_decode (low_byte high_byte : Z) : Z :=
  low_byte + 256 * high_byte.

(**
  [le16_lo] extracts the low byte of a 16-bit integer.

  Takes [word_value] ([Z]) which is the 16-bit word.
*)
Definition le16_lo (word_value : Z) : Z := u8 word_value.

(**
  [le16_hi] extracts the high byte of a 16-bit integer.

  Takes [word_value] ([Z]) which is the 16-bit word.
*)
Definition le16_hi (word_value : Z) : Z := u8 (word_value / 256).

(**
  [le16_decode_bound] proves [le16_decode] yields a valid uint16 for bytes.

  Takes [low_byte] ([Z]) which is the low input byte.
  Takes [high_byte] ([Z]) which is the high input byte.
*)
Lemma le16_decode_bound : forall low_byte high_byte,
  is_byte low_byte ->
  is_byte high_byte ->
  is_u16 (le16_decode low_byte high_byte).
Proof.
  intros low_byte high_byte Hlow Hhigh.
  unfold is_byte, is_u16, le16_decode, u8_mod, u16_mod in *.
  lia.
Qed.

(**
  [le16_roundtrip_word] proves byte extraction and recombination recover any uint16
  word.

  Takes [word_value] ([Z]) which is the valid 16-bit word.
*)
Lemma le16_roundtrip_word : forall word_value,
  is_u16 word_value ->
  le16_decode (le16_lo word_value) (le16_hi word_value) = word_value.
Proof.
  intros word_value Hword.
  unfold is_u16, u16_mod, le16_decode, le16_lo, le16_hi, u8, wrap, u8_mod in *.
  rewrite Z.mod_small with (a := word_value / 256) (b := 256)
    by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  pose proof (Z.div_mod word_value 256 ltac:(lia)) as Hdm.
  lia.
Qed.

(**
  [le16_roundtrip_bytes] proves decoding and re-extracting recovers both bytes.

  Takes [low_byte] ([Z]) which is the low input byte.
  Takes [high_byte] ([Z]) which is the high input byte.
*)
Lemma le16_roundtrip_bytes : forall low_byte high_byte,
  is_byte low_byte ->
  is_byte high_byte ->
  le16_lo (le16_decode low_byte high_byte) = low_byte /\
  le16_hi (le16_decode low_byte high_byte) = high_byte.
Proof.
  intros low_byte high_byte Hlow Hhigh.
  unfold is_byte, le16_decode, le16_lo, le16_hi, u8, wrap, u8_mod in *.
  split.
  - symmetry.
    apply Z.mod_unique with (q := high_byte); lia.
  - replace ((low_byte + 256 * high_byte) / 256) with high_byte
      by (apply Z.div_unique with (r := low_byte); lia).
    apply Z.mod_small.
    exact Hhigh.
Qed.

(**
  [le32_decode] decodes four little-endian bytes into a 32-bit integer.

  Takes [byte0] ([Z]) which is byte 0 (least significant).
  Takes [byte1] ([Z]) which is byte 1.
  Takes [byte2] ([Z]) which is byte 2.
  Takes [byte3] ([Z]) which is byte 3 (most significant).
*)
Definition le32_decode (byte0 byte1 byte2 byte3 : Z) : Z :=
  byte0 + 256 * (byte1 + 256 * (byte2 + 256 * byte3)).

(**
  [le32_b0] extracts byte 0 of a 32-bit integer.

  Takes [word_value] ([Z]) which is the 32-bit word.
*)
Definition le32_b0 (word_value : Z) : Z := u8 word_value.

(**
  [le32_b1] extracts byte 1 of a 32-bit integer.

  Takes [word_value] ([Z]) which is the 32-bit word.
*)
Definition le32_b1 (word_value : Z) : Z := u8 (word_value / 256).

(**
  [le32_b2] extracts byte 2 of a 32-bit integer.

  Takes [word_value] ([Z]) which is the 32-bit word.
*)
Definition le32_b2 (word_value : Z) : Z := u8 (word_value / 65536).

(**
  [le32_b3] extracts byte 3 of a 32-bit integer.

  Takes [word_value] ([Z]) which is the 32-bit word.
*)
Definition le32_b3 (word_value : Z) : Z := u8 (word_value / 16777216).

(**
  [le32_decode_bound] proves [le32_decode] yields a valid uint32 for bytes.

  Takes [byte0] ([Z]) which is byte 0.
  Takes [byte1] ([Z]) which is byte 1.
  Takes [byte2] ([Z]) which is byte 2.
  Takes [byte3] ([Z]) which is byte 3.
*)
Lemma le32_decode_bound : forall byte0 byte1 byte2 byte3,
  is_byte byte0 ->
  is_byte byte1 ->
  is_byte byte2 ->
  is_byte byte3 ->
  is_u32 (le32_decode byte0 byte1 byte2 byte3).
Proof.
  intros byte0 byte1 byte2 byte3 Hb0 Hb1 Hb2 Hb3.
  unfold is_byte, is_u32, le32_decode, u8_mod, u32_mod in *.
  lia.
Qed.

(**
  [le32_roundtrip_word] proves byte extraction and recombination recover any uint32
  word.

  Takes [word_value] ([Z]) which is the valid 32-bit word.
*)
Lemma le32_roundtrip_word : forall word_value,
  is_u32 word_value ->
  le32_decode (le32_b0 word_value) (le32_b1 word_value)
    (le32_b2 word_value) (le32_b3 word_value) = word_value.
Proof.
  intros word_value Hword.
  unfold is_u32, u32_mod, le32_decode, le32_b0, le32_b1, le32_b2, le32_b3,
    u8, wrap, u8_mod in *.
  set (quot1 := word_value / 256).
  set (quot2 := word_value / 65536).
  set (quot3 := word_value / 16777216).
  assert (Hq1 : word_value = 256 * quot1 + word_value mod 256)
    by (apply Z.div_mod; lia).
  assert (Hq2_eq : quot2 = quot1 / 256).
  { unfold quot2, quot1. rewrite Z.div_div by lia. reflexivity. }
  assert (Hq3_eq : quot3 = quot2 / 256).
  { unfold quot3, quot2. rewrite Z.div_div by lia. reflexivity. }
  assert (Hq1_dm : quot1 = 256 * quot2 + quot1 mod 256).
  { rewrite Hq2_eq. apply Z.div_mod. lia. }
  assert (Hq2_dm : quot2 = 256 * quot3 + quot2 mod 256).
  { rewrite Hq3_eq. apply Z.div_mod. lia. }
  assert (Hq3_small : 0 <= quot3 < 256).
  { unfold quot3. split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia. }
  rewrite Z.mod_small with (a := quot3) (b := 256) by exact Hq3_small.
  lia.
Qed.

(**
  [le32_roundtrip_bytes] proves decoding and re-extracting recovers all four bytes.

  Takes [byte0] ([Z]) which is byte 0.
  Takes [byte1] ([Z]) which is byte 1.
  Takes [byte2] ([Z]) which is byte 2.
  Takes [byte3] ([Z]) which is byte 3.
*)
Lemma le32_roundtrip_bytes : forall byte0 byte1 byte2 byte3,
  is_byte byte0 ->
  is_byte byte1 ->
  is_byte byte2 ->
  is_byte byte3 ->
  le32_b0 (le32_decode byte0 byte1 byte2 byte3) = byte0 /\
  le32_b1 (le32_decode byte0 byte1 byte2 byte3) = byte1 /\
  le32_b2 (le32_decode byte0 byte1 byte2 byte3) = byte2 /\
  le32_b3 (le32_decode byte0 byte1 byte2 byte3) = byte3.
Proof.
  intros byte0 byte1 byte2 byte3 Hb0 Hb1 Hb2 Hb3.
  unfold is_byte, le32_decode, le32_b0, le32_b1, le32_b2, le32_b3,
    u8, wrap, u8_mod in *.
  set (word_value := byte0 + 256 * (byte1 + 256 * (byte2 + 256 * byte3))).
  assert (Hd1 : word_value / 256 = byte1 + 256 * (byte2 + 256 * byte3)).
  { unfold word_value. symmetry. apply Z.div_unique with (r := byte0); lia. }
  assert (Hd2 : word_value / 65536 = byte2 + 256 * byte3).
  {
    unfold word_value.
    symmetry.
    apply Z.div_unique with (r := byte0 + 256 * byte1); lia.
  }
  assert (Hd3 : word_value / 16777216 = byte3).
  {
    unfold word_value.
    symmetry.
    apply Z.div_unique with (r := byte0 + 256 * (byte1 + 256 * byte2)); lia.
  }
  repeat split.
  - unfold word_value.
    symmetry.
    apply Z.mod_unique with (q := byte1 + 256 * (byte2 + 256 * byte3)); lia.
  - rewrite Hd1.
    symmetry.
    apply Z.mod_unique with (q := byte2 + 256 * byte3); lia.
  - rewrite Hd2.
    symmetry.
    apply Z.mod_unique with (q := byte3); lia.
  - rewrite Hd3.
    apply Z.mod_small.
    exact Hb3.
Qed.

(**
  [offset_delta_encode16] computes wrapping 16-bit offset differences from 0.

  Takes [offsets] ([list Z]) which holds the original 16-bit offsets.
*)
Definition offset_delta_encode16 (offsets : list Z) : list Z :=
  delta_encode_mod_from u16_mod 0 offsets.

(**
  [offset_delta_decode16] restores 16-bit offsets via wrapping prefix sums.

  Takes [deltas] ([list Z]) which holds the 16-bit offset differences.
*)
Definition offset_delta_decode16 (deltas : list Z) : list Z :=
  delta_decode_mod_from u16_mod 0 deltas.

(**
  [offset_delta_encode32] computes wrapping 32-bit offset differences from 0.

  Takes [offsets] ([list Z]) which holds the original 32-bit offsets.
*)
Definition offset_delta_encode32 (offsets : list Z) : list Z :=
  delta_encode_mod_from u32_mod 0 offsets.

(**
  [offset_delta_decode32] restores 32-bit offsets via wrapping prefix sums.

  Takes [deltas] ([list Z]) which holds the 32-bit offset differences.
*)
Definition offset_delta_decode32 (deltas : list Z) : list Z :=
  delta_decode_mod_from u32_mod 0 deltas.

(**
  [offset_delta16_bijective] proves wrapping uint16 offset-delta bijectivity in both
  encode-then-decode and decode-then-encode directions.
*)
Theorem offset_delta16_bijective :
  (forall offsets,
    Forall is_u16 offsets ->
    offset_delta_decode16 (offset_delta_encode16 offsets) = offsets) /\
  (forall deltas,
    Forall is_u16 deltas ->
    offset_delta_encode16 (offset_delta_decode16 deltas) = deltas).
Proof.
  split; intros values Hvalues;
  unfold offset_delta_decode16, offset_delta_encode16, is_u16, u16_mod in *.
  - apply delta_decode_encode_mod; [lia | exact Hvalues].
  - apply delta_encode_decode_mod; [lia | exact Hvalues].
Qed.

(**
  [offset_delta32_bijective] proves wrapping uint32 offset-delta bijectivity in both
  encode-then-decode and decode-then-encode directions.
*)
Theorem offset_delta32_bijective :
  (forall offsets,
    Forall is_u32 offsets ->
    offset_delta_decode32 (offset_delta_encode32 offsets) = offsets) /\
  (forall deltas,
    Forall is_u32 deltas ->
    offset_delta_encode32 (offset_delta_decode32 deltas) = deltas).
Proof.
  split; intros values Hvalues;
  unfold offset_delta_decode32, offset_delta_encode32, is_u32, u32_mod in *.
  - apply delta_decode_encode_mod; [lia | exact Hvalues].
  - apply delta_encode_decode_mod; [lia | exact Hvalues].
Qed.

(**
  [read_le16_list] reads [count] little-endian uint16 words from a flat byte list.

  Takes [count] ([nat]) which counts the 16-bit entries.
  Takes [bytes] ([list Z]) which holds at least [2 * count] bytes.
*)
Definition read_le16_list (count : nat) (bytes : list Z) : list Z :=
  map
    (fun index =>
      le16_decode (nth (2 * index)%nat bytes 0) (nth (2 * index + 1)%nat bytes 0))
    (seq 0 count).

(**
  [write_le16_list] serialises a list of uint16 words in little-endian order.

  Takes [words] ([list Z]) which holds the 16-bit words.
*)
Fixpoint write_le16_list (words : list Z) : list Z :=
  match words with
  | [] => []
  | word_value :: rest =>
      le16_lo word_value :: le16_hi word_value :: write_le16_list rest
  end.

(**
  [split_u16_cols] packs a list of uint16 values into [low_col ++ high_col].

  Takes [words] ([list Z]) which holds the 16-bit delta words.
*)
Definition split_u16_cols (words : list Z) : list Z :=
  map le16_lo words ++ map le16_hi words.

(**
  [join_u16_cols] reconstructs [count] uint16 values from [low_col ++ high_col].

  Takes [count] ([nat]) which counts the entries.
  Takes [bytes] ([list Z]) which holds [2 * count] column bytes.
*)
Definition join_u16_cols (count : nat) (bytes : list Z) : list Z :=
  map
    (fun index =>
      le16_decode (nth index bytes 0) (nth (count + index)%nat bytes 0))
    (seq 0 count).

(**
  [join_u16_cols_fast] models the [wire.AllZero(high)] fast path of [restoreOffsets16],
  reading only the low column bytes.

  Takes [count] ([nat]) which counts the entries.
  Takes [bytes] ([list Z]) which holds [2 * count] column bytes with zero high column.
*)
Definition join_u16_cols_fast (count : nat) (bytes : list Z) : list Z :=
  map (fun index => nth index bytes 0) (seq 0 count).

(**
  [shuffle_offsets16] models [shuffleOffsets16] end-to-end on byte slices.

  Takes [bytes] ([list Z]) which holds the little-endian 16-bit offset table.
*)
Definition shuffle_offsets16 (bytes : list Z) : list Z :=
  split_u16_cols
    (offset_delta_encode16 (read_le16_list (length bytes / 2) bytes)).

(**
  [restore_offsets16] models [restoreOffsets16] (general path) on byte slices.

  Takes [bytes] ([list Z]) which holds the two delta byte columns.
*)
Definition restore_offsets16 (bytes : list Z) : list Z :=
  write_le16_list
    (offset_delta_decode16 (join_u16_cols (length bytes / 2) bytes)).

(**
  [restore_offsets16_fast] models the [wire.AllZero(high)] fast path of
  [restoreOffsets16].

  Takes [bytes] ([list Z]) which holds the two delta byte columns.
*)
Definition restore_offsets16_fast (bytes : list Z) : list Z :=
  write_le16_list
    (offset_delta_decode16 (join_u16_cols_fast (length bytes / 2) bytes)).

(**
  [write_le16_list_length] proves [write_le16_list] produces [2 * length words] bytes.

  Takes [words] ([list Z]) which holds the 16-bit words.
*)
Lemma write_le16_list_length : forall words,
  length (write_le16_list words) = (2 * length words)%nat.
Proof.
  induction words as [| word_value rest IH].
  - reflexivity.
  - simpl.
    lia.
Qed.

(**
  [write_le16_list_nth_even] gives the even-index bytes of [write_le16_list].

  Takes [words] ([list Z]) which holds the 16-bit words.
  Takes [index] ([nat]) which selects the word index.
*)
Lemma write_le16_list_nth_even : forall words index,
  (index < length words)%nat ->
  nth (2 * index)%nat (write_le16_list words) 0 = le16_lo (nth index words 0).
Proof.
  induction words as [| word_value rest IH]; intros index Hindex.
  - simpl in Hindex.
    lia.
  - destruct index as [| prior].
    + reflexivity.
    + simpl in Hindex.
      replace (2 * S prior)%nat with (S (S (2 * prior)))%nat by lia.
      simpl.
      apply IH.
      lia.
Qed.

(**
  [write_le16_list_nth_odd] gives the odd-index bytes of [write_le16_list].

  Takes [words] ([list Z]) which holds the 16-bit words.
  Takes [index] ([nat]) which selects the word index.
*)
Lemma write_le16_list_nth_odd : forall words index,
  (index < length words)%nat ->
  nth (2 * index + 1)%nat (write_le16_list words) 0 = le16_hi (nth index words 0).
Proof.
  induction words as [| word_value rest IH]; intros index Hindex.
  - simpl in Hindex.
    lia.
  - destruct index as [| prior].
    + reflexivity.
    + simpl in Hindex.
      replace (2 * S prior + 1)%nat with (S (S (2 * prior + 1)))%nat by lia.
      simpl.
      apply IH.
      lia.
Qed.

(**
  [join_split_u16_cols] proves [join_u16_cols] inverts [split_u16_cols].

  Takes [words] ([list Z]) which holds valid 16-bit words.
*)
Lemma join_split_u16_cols : forall words,
  Forall is_u16 words ->
  join_u16_cols (length words) (split_u16_cols words) = words.
Proof.
  intros words Hwords.
  unfold join_u16_cols, split_u16_cols.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite length_map, length_seq.
    reflexivity.
  - intros index Hindex.
    rewrite length_map, length_seq in Hindex.
    rewrite nth_map_seq by exact Hindex.
    simpl.
    rewrite app_nth1 by (rewrite length_map; exact Hindex).
    rewrite app_nth2 by (rewrite length_map; lia).
    rewrite length_map.
    replace (length words + index - length words)%nat with index by lia.
    rewrite !nth_map_Z by exact Hindex.
    apply le16_roundtrip_word.
    rewrite Forall_forall in Hwords.
    apply Hwords.
    apply nth_In.
    exact Hindex.
Qed.

(**
  [write_read_le16_list] proves [write_le16_list] inverts [read_le16_list].

  Takes [count] ([nat]) which counts the 16-bit entries.
  Takes [bytes] ([list Z]) which holds [2 * count] valid bytes.
*)
Lemma write_read_le16_list : forall count bytes,
  length bytes = (2 * count)%nat ->
  Forall is_byte bytes ->
  write_le16_list (read_le16_list count bytes) = bytes.
Proof.
  intros count bytes Hlength Hbytes.
  unfold read_le16_list.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite write_le16_list_length, length_map, length_seq.
    lia.
  - intros position Hpos.
    rewrite write_le16_list_length, length_map, length_seq in Hpos.
    assert (Hquot : (position / 2 < count)%nat)
      by (apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hrem : (position mod 2 = 0 \/ position mod 2 = 1)%nat).
    { pose proof (Nat.mod_upper_bound position 2 ltac:(lia)). lia. }
    assert (Hdm : position = (2 * (position / 2) + position mod 2)%nat)
      by (apply Nat.div_mod; lia).
    assert (Hb0 : is_byte (nth (2 * (position / 2))%nat bytes 0)).
    { rewrite Forall_forall in Hbytes. apply Hbytes. apply nth_In. lia. }
    assert (Hb1 : is_byte (nth (2 * (position / 2) + 1)%nat bytes 0)).
    { rewrite Forall_forall in Hbytes. apply Hbytes. apply nth_In. lia. }
    destruct Hrem as [H0 | H1].
    + rewrite Hdm, H0, Nat.add_0_r.
      rewrite write_le16_list_nth_even
        by (rewrite length_map, length_seq; exact Hquot).
      rewrite nth_map_seq by exact Hquot.
      rewrite Nat.add_0_l.
      exact (proj1 (le16_roundtrip_bytes _ _ Hb0 Hb1)).
    + rewrite Hdm, H1.
      rewrite write_le16_list_nth_odd
        by (rewrite length_map, length_seq; exact Hquot).
      rewrite nth_map_seq by exact Hquot.
      rewrite Nat.add_0_l.
      exact (proj2 (le16_roundtrip_bytes _ _ Hb0 Hb1)).
Qed.

(**
  [read_write_le16_list] proves [read_le16_list] inverts [write_le16_list].

  Takes [words] ([list Z]) which holds valid 16-bit words.
*)
Lemma read_write_le16_list : forall words,
  Forall is_u16 words ->
  read_le16_list (length words) (write_le16_list words) = words.
Proof.
  intros words Hwords.
  unfold read_le16_list.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite length_map, length_seq.
    reflexivity.
  - intros index Hindex.
    rewrite length_map, length_seq in Hindex.
    rewrite nth_map_seq by exact Hindex.
    rewrite Nat.add_0_l.
    rewrite write_le16_list_nth_even by exact Hindex.
    rewrite write_le16_list_nth_odd by exact Hindex.
    apply le16_roundtrip_word.
    rewrite Forall_forall in Hwords.
    apply Hwords.
    apply nth_In.
    exact Hindex.
Qed.

(**
  [split_join_u16_cols] proves [split_u16_cols] inverts [join_u16_cols].

  Takes [count] ([nat]) which counts the 16-bit entries.
  Takes [bytes] ([list Z]) which holds [2 * count] valid bytes.
*)
Lemma split_join_u16_cols : forall count bytes,
  length bytes = (2 * count)%nat ->
  Forall is_byte bytes ->
  split_u16_cols (join_u16_cols count bytes) = bytes.
Proof.
  intros count bytes Hlength Hbytes.
  unfold split_u16_cols, join_u16_cols.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite length_app, !length_map, length_seq.
    lia.
  - intros position Hpos.
    assert (Hbyte : forall index, (index < 2 * count)%nat ->
      is_byte (nth index bytes 0)).
    { intros index Hindex. rewrite Forall_forall in Hbytes. apply Hbytes. apply nth_In. lia. }
    rewrite length_app, !length_map, length_seq in Hpos.
    destruct (Nat.lt_ge_cases position count) as [Hlo | Hhi].
    + rewrite app_nth1 by (rewrite !length_map, length_seq; exact Hlo).
      rewrite nth_map_Z by (rewrite length_map, length_seq; exact Hlo).
      rewrite nth_map_seq by exact Hlo.
      rewrite Nat.add_0_l.
      exact (proj1 (le16_roundtrip_bytes _ _
        (Hbyte position ltac:(lia))
        (Hbyte (count + position)%nat ltac:(lia)))).
    + rewrite app_nth2 by (rewrite !length_map, length_seq; exact Hhi).
      rewrite !length_map, length_seq.
      set (offset := (position - count)%nat).
      assert (Hoffset : (offset < count)%nat) by lia.
      rewrite nth_map_Z by (rewrite length_map, length_seq; exact Hoffset).
      rewrite nth_map_seq by exact Hoffset.
      rewrite Nat.add_0_l.
      replace (count + offset)%nat with position by lia.
      exact (proj2 (le16_roundtrip_bytes _ _
        (Hbyte offset ltac:(lia))
        (Hbyte position ltac:(lia)))).
Qed.

(**
  [restore_shuffle_offsets16] proves exact round-trip of 16-bit offset shuffling and
  restoration on byte slices.

  Takes [count] ([nat]) which counts the 16-bit offset entries.
  Takes [bytes] ([list Z]) which holds [2 * count] valid bytes.
*)
Theorem restore_shuffle_offsets16 : forall count bytes,
  length bytes = (2 * count)%nat ->
  Forall is_byte bytes ->
  restore_offsets16 (shuffle_offsets16 bytes) = bytes.
Proof.
  intros count bytes Hlength Hbytes.
  unfold restore_offsets16, shuffle_offsets16.
  assert (Hdiv : (length bytes / 2 = count)%nat).
  { rewrite Hlength, Nat.mul_comm, Nat.div_mul by lia. reflexivity. }
  rewrite Hdiv.
  set (words := read_le16_list count bytes).
  assert (Hwords_len : length words = count).
  { unfold words, read_le16_list. rewrite length_map, length_seq. reflexivity. }
  assert (Hwords_u16 : Forall is_u16 words).
  {
    unfold words, read_le16_list.
    apply Forall_map, Forall_forall.
    intros index Hindex.
    apply in_seq in Hindex.
    apply le16_decode_bound;
    rewrite Forall_forall in Hbytes; apply Hbytes; apply nth_In; lia.
  }
  assert (Henc_len : length (offset_delta_encode16 words) = count).
  { unfold offset_delta_encode16. rewrite delta_encode_mod_length. exact Hwords_len. }
  assert (Henc_u16 : Forall is_u16 (offset_delta_encode16 words)).
  { unfold offset_delta_encode16, is_u16, u16_mod. apply delta_encode_mod_range. lia. }
  assert (Hsp_len : length (split_u16_cols (offset_delta_encode16 words)) = (2 * count)%nat).
  { unfold split_u16_cols. rewrite length_app, !length_map, Henc_len. lia. }
  rewrite Hsp_len, Nat.mul_comm, Nat.div_mul by lia.
  rewrite <- Henc_len.
  rewrite join_split_u16_cols by exact Henc_u16.
  rewrite (proj1 offset_delta16_bijective) by exact Hwords_u16.
  apply write_read_le16_list; assumption.
Qed.

(**
  [shuffle_restore_offsets16] proves reverse bijectivity of 16-bit offset shuffling and
  restoration on byte slices.

  Takes [count] ([nat]) which counts the 16-bit offset entries.
  Takes [bytes] ([list Z]) which holds [2 * count] valid bytes.
*)
Theorem shuffle_restore_offsets16 : forall count bytes,
  length bytes = (2 * count)%nat ->
  Forall is_byte bytes ->
  shuffle_offsets16 (restore_offsets16 bytes) = bytes.
Proof.
  intros count bytes Hlength Hbytes.
  unfold restore_offsets16, shuffle_offsets16.
  assert (Hdiv : (length bytes / 2 = count)%nat).
  { rewrite Hlength, Nat.mul_comm, Nat.div_mul by lia. reflexivity. }
  rewrite Hdiv.
  set (deltas := join_u16_cols count bytes).
  assert (Hdeltas_len : length deltas = count).
  { unfold deltas, join_u16_cols. rewrite length_map, length_seq. reflexivity. }
  assert (Hdeltas_u16 : Forall is_u16 deltas).
  {
    unfold deltas, join_u16_cols.
    apply Forall_map, Forall_forall.
    intros index Hindex.
    apply in_seq in Hindex.
    apply le16_decode_bound;
    rewrite Forall_forall in Hbytes; apply Hbytes; apply nth_In; lia.
  }
  assert (Hdec_len : length (offset_delta_decode16 deltas) = count).
  { unfold offset_delta_decode16. rewrite delta_decode_mod_length. exact Hdeltas_len. }
  assert (Hdec_u16 : Forall is_u16 (offset_delta_decode16 deltas)).
  { unfold offset_delta_decode16, is_u16, u16_mod. apply delta_decode_mod_range. lia. }
  rewrite write_le16_list_length, Hdec_len, Nat.mul_comm, Nat.div_mul by lia.
  rewrite <- Hdec_len.
  rewrite read_write_le16_list by exact Hdec_u16.
  rewrite (proj2 offset_delta16_bijective) by exact Hdeltas_u16.
  apply split_join_u16_cols; assumption.
Qed.

(**
  [restore_offsets16_allzero_equiv] proves that the [wire.AllZero(high)] fast path in
  [restoreOffsets16] produces the exact same bytes as the general path.

  Takes [count] ([nat]) which counts the 16-bit offset entries.
  Takes [bytes] ([list Z]) which holds [2 * count] bytes whose high half is all zero.
*)
Theorem restore_offsets16_allzero_equiv : forall count bytes,
  length bytes = (2 * count)%nat ->
  Forall (fun byte_value => byte_value = 0) (skipn count bytes) ->
  restore_offsets16_fast bytes = restore_offsets16 bytes.
Proof.
  intros count bytes Hlength Hzero.
  unfold restore_offsets16_fast, restore_offsets16.
  assert (Hdiv : (length bytes / 2 = count)%nat).
  { rewrite Hlength, Nat.mul_comm, Nat.div_mul by lia. reflexivity. }
  rewrite Hdiv.
  f_equal.
  f_equal.
  unfold join_u16_cols_fast, join_u16_cols.
  apply map_ext_in.
  intros index Hindex.
  apply in_seq in Hindex.
  unfold le16_decode.
  assert (Hhi : nth (count + index)%nat bytes 0 = 0).
  {
    rewrite <- nth_skipn.
    rewrite Forall_forall in Hzero.
    apply Hzero.
    apply nth_In.
    rewrite length_skipn.
    lia.
  }
  rewrite Hhi.
  lia.
Qed.

(**
  [read_le32_list] reads [count] little-endian uint32 words from a flat byte list.

  Takes [count] ([nat]) which counts the 32-bit entries.
  Takes [bytes] ([list Z]) which holds at least [4 * count] bytes.
*)
Definition read_le32_list (count : nat) (bytes : list Z) : list Z :=
  map
    (fun index =>
      le32_decode
        (nth (4 * index)%nat bytes 0)
        (nth (4 * index + 1)%nat bytes 0)
        (nth (4 * index + 2)%nat bytes 0)
        (nth (4 * index + 3)%nat bytes 0))
    (seq 0 count).

(**
  [write_le32_list] serialises a list of uint32 words in little-endian order.

  Takes [words] ([list Z]) which holds the 32-bit words.
*)
Fixpoint write_le32_list (words : list Z) : list Z :=
  match words with
  | [] => []
  | word_value :: rest =>
      le32_b0 word_value :: le32_b1 word_value ::
      le32_b2 word_value :: le32_b3 word_value :: write_le32_list rest
  end.

(**
  [split_u32_cols] packs a list of uint32 values into four equal byte columns.

  Takes [words] ([list Z]) which holds the 32-bit delta words.
*)
Definition split_u32_cols (words : list Z) : list Z :=
  map le32_b0 words ++ map le32_b1 words ++ map le32_b2 words ++ map le32_b3 words.

(**
  [join_u32_cols] reconstructs [count] uint32 values from four equal byte columns.

  Takes [count] ([nat]) which counts the entries.
  Takes [bytes] ([list Z]) which holds [4 * count] column bytes.
*)
Definition join_u32_cols (count : nat) (bytes : list Z) : list Z :=
  map
    (fun index =>
      le32_decode
        (nth index bytes 0)
        (nth (count + index)%nat bytes 0)
        (nth (2 * count + index)%nat bytes 0)
        (nth (3 * count + index)%nat bytes 0))
    (seq 0 count).

(**
  [join_u32_cols_fast] models the [wire.AllZero(input[count:])] fast path of
  [restoreOffsets32], reading only byte column 0.

  Takes [count] ([nat]) which counts the entries.
  Takes [bytes] ([list Z]) which holds [4 * count] column bytes.
*)
Definition join_u32_cols_fast (count : nat) (bytes : list Z) : list Z :=
  map (fun index => nth index bytes 0) (seq 0 count).

(**
  [shuffle_offsets32] models [shuffleOffsets32] end-to-end on byte slices.

  Takes [bytes] ([list Z]) which holds the little-endian 32-bit offset table.
*)
Definition shuffle_offsets32 (bytes : list Z) : list Z :=
  split_u32_cols
    (offset_delta_encode32 (read_le32_list (length bytes / 4) bytes)).

(**
  [restore_offsets32] models [restoreOffsets32] (general path) on byte slices.

  Takes [bytes] ([list Z]) which holds the four delta byte columns.
*)
Definition restore_offsets32 (bytes : list Z) : list Z :=
  write_le32_list
    (offset_delta_decode32 (join_u32_cols (length bytes / 4) bytes)).

(**
  [restore_offsets32_fast] models the [wire.AllZero(input[count:])] fast path of
  [restoreOffsets32].

  Takes [bytes] ([list Z]) which holds the four delta byte columns.
*)
Definition restore_offsets32_fast (bytes : list Z) : list Z :=
  write_le32_list
    (offset_delta_decode32 (join_u32_cols_fast (length bytes / 4) bytes)).

(**
  [write_le32_list_length] proves [write_le32_list] produces [4 * length words] bytes.

  Takes [words] ([list Z]) which holds the 32-bit words.
*)
Lemma write_le32_list_length : forall words,
  length (write_le32_list words) = (4 * length words)%nat.
Proof.
  induction words as [| word_value rest IH].
  - reflexivity.
  - simpl.
    lia.
Qed.

(**
  [write_le32_list_nth] extracts each of the four byte lanes of [write_le32_list].

  Takes [words] ([list Z]) which holds the 32-bit words.
  Takes [index] ([nat]) which selects the word index.
*)
Lemma write_le32_list_nth : forall words index,
  (index < length words)%nat ->
  nth (4 * index)%nat (write_le32_list words) 0 = le32_b0 (nth index words 0) /\
  nth (4 * index + 1)%nat (write_le32_list words) 0 = le32_b1 (nth index words 0) /\
  nth (4 * index + 2)%nat (write_le32_list words) 0 = le32_b2 (nth index words 0) /\
  nth (4 * index + 3)%nat (write_le32_list words) 0 = le32_b3 (nth index words 0).
Proof.
  induction words as [| word_value rest IH]; intros index Hindex.
  - simpl in Hindex.
    lia.
  - destruct index as [| prior].
    + repeat split; reflexivity.
    + simpl in Hindex.
      replace (4 * S prior)%nat with (S (S (S (S (4 * prior)))))%nat by lia.
      replace (4 * S prior + 1)%nat with (S (S (S (S (4 * prior + 1)))))%nat by lia.
      replace (4 * S prior + 2)%nat with (S (S (S (S (4 * prior + 2)))))%nat by lia.
      replace (4 * S prior + 3)%nat with (S (S (S (S (4 * prior + 3)))))%nat by lia.
      simpl.
      apply IH.
      lia.
Qed.

(**
  [join_split_u32_cols] proves [join_u32_cols] inverts [split_u32_cols].

  Takes [words] ([list Z]) which holds valid 32-bit words.
*)
Lemma join_split_u32_cols : forall words,
  Forall is_u32 words ->
  join_u32_cols (length words) (split_u32_cols words) = words.
Proof.
  intros words Hwords.
  unfold join_u32_cols, split_u32_cols.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite length_map, length_seq.
    reflexivity.
  - intros index Hindex.
    rewrite length_map, length_seq in Hindex.
    rewrite nth_map_seq by exact Hindex.
    rewrite Nat.add_0_l.
    set (count := length words).
    assert (Hb0 :
      nth index
        (map le32_b0 words ++ map le32_b1 words ++
         map le32_b2 words ++ map le32_b3 words) 0 =
      le32_b0 (nth index words 0)).
    {
      rewrite app_nth1 by (rewrite length_map; exact Hindex).
      apply nth_map_Z; exact Hindex.
    }
    assert (Hb1 :
      nth (count + index)%nat
        (map le32_b0 words ++ map le32_b1 words ++
         map le32_b2 words ++ map le32_b3 words) 0 =
      le32_b1 (nth index words 0)).
    {
      rewrite app_nth2 by (rewrite length_map; unfold count; lia).
      rewrite length_map.
      replace (count + index - length words)%nat with index by (unfold count; lia).
      rewrite app_nth1 by (rewrite length_map; exact Hindex).
      apply nth_map_Z; exact Hindex.
    }
    assert (Hb2 :
      nth (2 * count + index)%nat
        (map le32_b0 words ++ map le32_b1 words ++
         map le32_b2 words ++ map le32_b3 words) 0 =
      le32_b2 (nth index words 0)).
    {
      rewrite app_nth2 by (rewrite length_map; unfold count; lia).
      rewrite length_map.
      rewrite app_nth2 by (rewrite length_map; unfold count; lia).
      rewrite length_map.
      replace (2 * count + index - length words - length words)%nat
        with index by (unfold count; lia).
      rewrite app_nth1 by (rewrite length_map; exact Hindex).
      apply nth_map_Z; exact Hindex.
    }
    assert (Hb3 :
      nth (3 * count + index)%nat
        (map le32_b0 words ++ map le32_b1 words ++
         map le32_b2 words ++ map le32_b3 words) 0 =
      le32_b3 (nth index words 0)).
    {
      rewrite app_nth2 by (rewrite length_map; unfold count; lia).
      rewrite length_map.
      rewrite app_nth2 by (rewrite length_map; unfold count; lia).
      rewrite length_map.
      rewrite app_nth2 by (rewrite length_map; unfold count; lia).
      rewrite length_map.
      replace (3 * count + index - length words - length words - length words)%nat
        with index by (unfold count; lia).
      apply nth_map_Z; exact Hindex.
    }
    rewrite Hb0, Hb1, Hb2, Hb3.
    apply le32_roundtrip_word.
    rewrite Forall_forall in Hwords.
    apply Hwords.
    apply nth_In.
    exact Hindex.
Qed.

(**
  [write_read_le32_list] proves [write_le32_list] inverts [read_le32_list].

  Takes [count] ([nat]) which counts the 32-bit entries.
  Takes [bytes] ([list Z]) which holds [4 * count] valid bytes.
*)
Lemma write_read_le32_list : forall count bytes,
  length bytes = (4 * count)%nat ->
  Forall is_byte bytes ->
  write_le32_list (read_le32_list count bytes) = bytes.
Proof.
  intros count bytes Hlength Hbytes.
  unfold read_le32_list.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite write_le32_list_length, length_map, length_seq.
    lia.
  - intros position Hpos.
    rewrite write_le32_list_length, length_map, length_seq in Hpos.
    set (quotient := (position / 4)%nat).
    set (remainder := (position mod 4)%nat).
    assert (Hq : (quotient < count)%nat)
      by (unfold quotient; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hdm : position = (4 * quotient + remainder)%nat)
      by (unfold quotient, remainder; apply Nat.div_mod; lia).
    assert (Hr : (remainder = 0 \/ remainder = 1 \/ remainder = 2 \/ remainder = 3)%nat).
    { unfold remainder. pose proof (Nat.mod_upper_bound position 4 ltac:(lia)). lia. }
    assert (Hb0 : is_byte (nth (4 * quotient)%nat bytes 0)).
    { rewrite Forall_forall in Hbytes. apply Hbytes. apply nth_In. lia. }
    assert (Hb1 : is_byte (nth (4 * quotient + 1)%nat bytes 0)).
    { rewrite Forall_forall in Hbytes. apply Hbytes. apply nth_In. lia. }
    assert (Hb2 : is_byte (nth (4 * quotient + 2)%nat bytes 0)).
    { rewrite Forall_forall in Hbytes. apply Hbytes. apply nth_In. lia. }
    assert (Hb3 : is_byte (nth (4 * quotient + 3)%nat bytes 0)).
    { rewrite Forall_forall in Hbytes. apply Hbytes. apply nth_In. lia. }
    pose proof (write_le32_list_nth
      (map
        (fun index =>
          le32_decode
            (nth (4 * index)%nat bytes 0) (nth (4 * index + 1)%nat bytes 0)
            (nth (4 * index + 2)%nat bytes 0) (nth (4 * index + 3)%nat bytes 0))
        (seq 0 count)) quotient ltac:(rewrite length_map, length_seq; exact Hq))
      as (Hl0 & Hl1 & Hl2 & Hl3).
    assert (Hmq :
      nth quotient
        (map
          (fun index =>
            le32_decode
              (nth (4 * index)%nat bytes 0) (nth (4 * index + 1)%nat bytes 0)
              (nth (4 * index + 2)%nat bytes 0) (nth (4 * index + 3)%nat bytes 0))
          (seq 0 count)) 0 =
      le32_decode
        (nth (4 * quotient)%nat bytes 0) (nth (4 * quotient + 1)%nat bytes 0)
        (nth (4 * quotient + 2)%nat bytes 0) (nth (4 * quotient + 3)%nat bytes 0)).
    {
      rewrite nth_map_seq by exact Hq.
      rewrite Nat.add_0_l.
      reflexivity.
    }
    pose proof (le32_roundtrip_bytes _ _ _ _ Hb0 Hb1 Hb2 Hb3)
      as (Hrt0 & Hrt1 & Hrt2 & Hrt3).
    destruct Hr as [Hr | [Hr | [Hr | Hr]]];
    rewrite Hdm, Hr; [rewrite Nat.add_0_r, Hl0, Hmq; exact Hrt0
                     | rewrite Hl1, Hmq; exact Hrt1
                     | rewrite Hl2, Hmq; exact Hrt2
                     | rewrite Hl3, Hmq; exact Hrt3].
Qed.

(**
  [read_write_le32_list] proves [read_le32_list] inverts [write_le32_list].

  Takes [words] ([list Z]) which holds valid 32-bit words.
*)
Lemma read_write_le32_list : forall words,
  Forall is_u32 words ->
  read_le32_list (length words) (write_le32_list words) = words.
Proof.
  intros words Hwords.
  unfold read_le32_list.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite length_map, length_seq.
    reflexivity.
  - intros index Hindex.
    rewrite length_map, length_seq in Hindex.
    rewrite nth_map_seq by exact Hindex.
    rewrite Nat.add_0_l.
    pose proof (write_le32_list_nth words index Hindex) as (H0 & H1 & H2 & H3).
    rewrite H0, H1, H2, H3.
    apply le32_roundtrip_word.
    rewrite Forall_forall in Hwords.
    apply Hwords.
    apply nth_In.
    exact Hindex.
Qed.

(**
  [split_join_u32_cols] proves [split_u32_cols] inverts [join_u32_cols].

  Takes [count] ([nat]) which counts the 32-bit entries.
  Takes [bytes] ([list Z]) which holds [4 * count] valid bytes.
*)
Lemma split_join_u32_cols : forall count bytes,
  length bytes = (4 * count)%nat ->
  Forall is_byte bytes ->
  split_u32_cols (join_u32_cols count bytes) = bytes.
Proof.
  intros count bytes Hlength Hbytes.
  unfold split_u32_cols, join_u32_cols.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite !length_app, !length_map, length_seq.
    lia.
  - intros position Hpos.
    assert (Hbyte : forall index, (index < 4 * count)%nat ->
      is_byte (nth index bytes 0)).
    { intros index Hindex. rewrite Forall_forall in Hbytes. apply Hbytes. apply nth_In. lia. }
    rewrite !length_app, !length_map, length_seq in Hpos.
    destruct (Nat.lt_ge_cases position count) as [H0 | Hge1].
    + rewrite app_nth1 by (rewrite !length_map, length_seq; exact H0).
      rewrite nth_map_Z by (rewrite length_map, length_seq; exact H0).
      rewrite nth_map_seq by exact H0.
      rewrite Nat.add_0_l.
      exact (proj1 (le32_roundtrip_bytes _ _ _ _
        (Hbyte position ltac:(lia))
        (Hbyte (count + position)%nat ltac:(lia))
        (Hbyte (2 * count + position)%nat ltac:(lia))
        (Hbyte (3 * count + position)%nat ltac:(lia)))).
    + rewrite app_nth2 by (rewrite !length_map, length_seq; exact Hge1).
      rewrite !length_map, length_seq.
      destruct (Nat.lt_ge_cases (position - count) count) as [H1 | Hge2].
      * rewrite app_nth1 by (rewrite !length_map, length_seq; exact H1).
        rewrite nth_map_Z by (rewrite length_map, length_seq; exact H1).
        rewrite nth_map_seq by exact H1.
        rewrite Nat.add_0_l.
        replace (count + (position - count))%nat with position by lia.
        exact (proj1 (proj2 (le32_roundtrip_bytes _ _ _ _
          (Hbyte (position - count)%nat ltac:(lia))
          (Hbyte position ltac:(lia))
          (Hbyte (2 * count + (position - count))%nat ltac:(lia))
          (Hbyte (3 * count + (position - count))%nat ltac:(lia))))).
      * rewrite app_nth2 by (rewrite !length_map, length_seq; exact Hge2).
        rewrite !length_map, length_seq.
        destruct (Nat.lt_ge_cases (position - count - count) count) as [H2 | Hge3].
        -- rewrite app_nth1 by (rewrite !length_map, length_seq; exact H2).
           rewrite nth_map_Z by (rewrite length_map, length_seq; exact H2).
           rewrite nth_map_seq by exact H2.
           rewrite Nat.add_0_l.
           replace (2 * count + (position - count - count))%nat with position by lia.
           exact (proj1 (proj2 (proj2 (le32_roundtrip_bytes _ _ _ _
             (Hbyte (position - count - count)%nat ltac:(lia))
             (Hbyte (count + (position - count - count))%nat ltac:(lia))
             (Hbyte position ltac:(lia))
             (Hbyte (3 * count + (position - count - count))%nat ltac:(lia)))))).
        -- rewrite app_nth2 by (rewrite !length_map, length_seq; exact Hge3).
           rewrite !length_map, length_seq.
           set (offset := (position - count - count - count)%nat).
           assert (Hoffset : (offset < count)%nat) by lia.
           rewrite nth_map_Z by (rewrite length_map, length_seq; exact Hoffset).
           rewrite nth_map_seq by exact Hoffset.
           rewrite Nat.add_0_l.
           replace (3 * count + offset)%nat with position by lia.
           exact (proj2 (proj2 (proj2 (le32_roundtrip_bytes _ _ _ _
             (Hbyte offset ltac:(lia))
             (Hbyte (count + offset)%nat ltac:(lia))
             (Hbyte (2 * count + offset)%nat ltac:(lia))
             (Hbyte position ltac:(lia)))))).
Qed.

(**
  [restore_shuffle_offsets32] proves exact round-trip of 32-bit offset shuffling and
  restoration on byte slices.

  Takes [count] ([nat]) which counts the 32-bit offset entries.
  Takes [bytes] ([list Z]) which holds [4 * count] valid bytes.
*)
Theorem restore_shuffle_offsets32 : forall count bytes,
  length bytes = (4 * count)%nat ->
  Forall is_byte bytes ->
  restore_offsets32 (shuffle_offsets32 bytes) = bytes.
Proof.
  intros count bytes Hlength Hbytes.
  unfold restore_offsets32, shuffle_offsets32.
  assert (Hdiv : (length bytes / 4 = count)%nat).
  { rewrite Hlength, Nat.mul_comm, Nat.div_mul by lia. reflexivity. }
  rewrite Hdiv.
  set (words := read_le32_list count bytes).
  assert (Hwords_len : length words = count).
  { unfold words, read_le32_list. rewrite length_map, length_seq. reflexivity. }
  assert (Hwords_u32 : Forall is_u32 words).
  {
    unfold words, read_le32_list.
    apply Forall_map, Forall_forall.
    intros index Hindex.
    apply in_seq in Hindex.
    apply le32_decode_bound;
    rewrite Forall_forall in Hbytes; apply Hbytes; apply nth_In; lia.
  }
  assert (Henc_len : length (offset_delta_encode32 words) = count).
  { unfold offset_delta_encode32. rewrite delta_encode_mod_length. exact Hwords_len. }
  assert (Henc_u32 : Forall is_u32 (offset_delta_encode32 words)).
  { unfold offset_delta_encode32, is_u32, u32_mod. apply delta_encode_mod_range. lia. }
  assert (Hsp_len : length (split_u32_cols (offset_delta_encode32 words)) = (4 * count)%nat).
  { unfold split_u32_cols. rewrite !length_app, !length_map, Henc_len. lia. }
  rewrite Hsp_len, Nat.mul_comm, Nat.div_mul by lia.
  rewrite <- Henc_len.
  rewrite join_split_u32_cols by exact Henc_u32.
  rewrite (proj1 offset_delta32_bijective) by exact Hwords_u32.
  apply write_read_le32_list; assumption.
Qed.

(**
  [shuffle_restore_offsets32] proves reverse bijectivity of 32-bit offset shuffling and
  restoration on byte slices.

  Takes [count] ([nat]) which counts the 32-bit offset entries.
  Takes [bytes] ([list Z]) which holds [4 * count] valid bytes.
*)
Theorem shuffle_restore_offsets32 : forall count bytes,
  length bytes = (4 * count)%nat ->
  Forall is_byte bytes ->
  shuffle_offsets32 (restore_offsets32 bytes) = bytes.
Proof.
  intros count bytes Hlength Hbytes.
  unfold restore_offsets32, shuffle_offsets32.
  assert (Hdiv : (length bytes / 4 = count)%nat).
  { rewrite Hlength, Nat.mul_comm, Nat.div_mul by lia. reflexivity. }
  rewrite Hdiv.
  set (deltas := join_u32_cols count bytes).
  assert (Hdeltas_len : length deltas = count).
  { unfold deltas, join_u32_cols. rewrite length_map, length_seq. reflexivity. }
  assert (Hdeltas_u32 : Forall is_u32 deltas).
  {
    unfold deltas, join_u32_cols.
    apply Forall_map, Forall_forall.
    intros index Hindex.
    apply in_seq in Hindex.
    apply le32_decode_bound;
    rewrite Forall_forall in Hbytes; apply Hbytes; apply nth_In; lia.
  }
  assert (Hdec_len : length (offset_delta_decode32 deltas) = count).
  { unfold offset_delta_decode32. rewrite delta_decode_mod_length. exact Hdeltas_len. }
  assert (Hdec_u32 : Forall is_u32 (offset_delta_decode32 deltas)).
  { unfold offset_delta_decode32, is_u32, u32_mod. apply delta_decode_mod_range. lia. }
  rewrite write_le32_list_length, Hdec_len, Nat.mul_comm, Nat.div_mul by lia.
  rewrite <- Hdec_len.
  rewrite read_write_le32_list by exact Hdec_u32.
  rewrite (proj2 offset_delta32_bijective) by exact Hdeltas_u32.
  apply split_join_u32_cols; assumption.
Qed.

(**
  [restore_offsets32_allzero_equiv] proves that the [wire.AllZero(input[count:])] fast
  path in [restoreOffsets32] produces the exact same bytes as the general path.

  Takes [count] ([nat]) which counts the 32-bit offset entries.
  Takes [bytes] ([list Z]) which holds [4 * count] bytes whose upper three columns are
  all zero.
*)
Theorem restore_offsets32_allzero_equiv : forall count bytes,
  length bytes = (4 * count)%nat ->
  Forall (fun byte_value => byte_value = 0) (skipn count bytes) ->
  restore_offsets32_fast bytes = restore_offsets32 bytes.
Proof.
  intros count bytes Hlength Hzero.
  unfold restore_offsets32_fast, restore_offsets32.
  assert (Hdiv : (length bytes / 4 = count)%nat).
  { rewrite Hlength, Nat.mul_comm, Nat.div_mul by lia. reflexivity. }
  rewrite Hdiv.
  f_equal.
  f_equal.
  unfold join_u32_cols_fast, join_u32_cols.
  apply map_ext_in.
  intros index Hindex.
  apply in_seq in Hindex.
  unfold le32_decode.
  assert (Htail : forall position,
    (count <= position < 4 * count)%nat -> nth position bytes 0 = 0).
  {
    intros position Hpos.
    replace position with (count + (position - count))%nat by lia.
    rewrite <- nth_skipn.
    rewrite Forall_forall in Hzero.
    apply Hzero.
    apply nth_In.
    rewrite length_skipn.
    lia.
  }
  rewrite (Htail (count + index)%nat) by lia.
  rewrite (Htail (2 * count + index)%nat) by lia.
  rewrite (Htail (3 * count + index)%nat) by lia.
  lia.
Qed.

(**
  [encode_uvarint_fuel] encodes a non-negative integer in canonical LEB128 unsigned
  varint form with fuel [fuel].

  Takes [fuel] ([nat]) which bounds the recursion depth.
  Takes [value] ([Z]) which is the non-negative value to encode.
*)
Fixpoint encode_uvarint_fuel (fuel : nat) (value : Z) : list Z :=
  match fuel with
  | 0%nat => [value mod 128]
  | S fuel_pred =>
      if value <? 128 then [value]
      else (128 + (value mod 128)) :: encode_uvarint_fuel fuel_pred (value / 128)
  end.

(**
  [encode_uvarint] encodes a uint64 in canonical LEB128 form (at most 10 bytes).

  Takes [value] ([Z]) which lies in [0, 2^64).
*)
Definition encode_uvarint (value : Z) : list Z :=
  encode_uvarint_fuel 10 value.

(**
  [decode_uvarint_raw] decodes up to [fuel] LEB128 bytes from the prefix of [bytes],
  returning the decoded integer and consumed byte count.

  Takes [fuel] ([nat]) which caps the byte count (10 for uint64).
  Takes [bytes] ([list Z]) which holds the byte stream.
*)
Fixpoint decode_uvarint_raw (fuel : nat) (bytes : list Z) : option (Z * nat) :=
  match fuel, bytes with
  | 0%nat, _ => None
  | S _, [] => None
  | S fuel_pred, byte_value :: rest =>
      if negb ((0 <=? byte_value) && (byte_value <? 256)) then None
      else if byte_value <? 128 then Some (byte_value, 1%nat)
      else
        match decode_uvarint_raw fuel_pred rest with
        | None => None
        | Some (high_part, consumed) =>
            Some ((byte_value - 128) + 128 * high_part, S consumed)
        end
  end.

(**
  [decode_uvarint_canon] decodes a canonical uint64 LEB128 varint, rejecting overflow
  and redundant trailing zero bytes, matching [decodeEscapedSuffixLength] in
  [zstd/frontcode.go].

  Takes [bytes] ([list Z]) which holds the byte stream after 0xFF.
*)
Definition decode_uvarint_canon (bytes : list Z) : option (Z * nat) :=
  match decode_uvarint_raw 10 bytes with
  | None => None
  | Some (value, consumed) =>
      if (value <? u64_mod) &&
         ((consumed <=? 1)%nat || negb (nth (consumed - 1)%nat bytes 0 =? 0))
      then Some (value, consumed)
      else None
  end.

(**
  [encode_uvarint_fuel_spec] proves exact prefix decoding, non-empty length, and
  canonical last-byte non-zero property for [encode_uvarint_fuel].

  Takes [fuel] ([nat]) which is the positive encoding fuel.
  Takes [value] ([Z]) which is the integer below [128^fuel].
  Takes [trailing] ([list Z]) which holds arbitrary bytes following the varint.
*)
Lemma encode_uvarint_fuel_spec : forall fuel value trailing,
  0 <= value < Z.pow 128 (Z.of_nat fuel) ->
  (1 <= fuel)%nat ->
  decode_uvarint_raw fuel (encode_uvarint_fuel fuel value ++ trailing) =
    Some (value, length (encode_uvarint_fuel fuel value)) /\
  (1 <= length (encode_uvarint_fuel fuel value) <= fuel)%nat /\
  ((1 < length (encode_uvarint_fuel fuel value))%nat ->
    nth (length (encode_uvarint_fuel fuel value) - 1)%nat
      (encode_uvarint_fuel fuel value ++ trailing) 0 <> 0).
Proof.
  induction fuel as [| fuel_pred IH]; intros value trailing Hval Hfuel.
  - lia.
  - cbn [encode_uvarint_fuel].
    destruct (Z.ltb_spec value 128) as [Hsmall | Hbig].
    + cbn [app decode_uvarint_raw length].
      replace ((0 <=? value) && (value <? 256))%bool with true by
        (symmetry;
         apply andb_true_iff;
         split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      replace (value <? 128) with true by (symmetry; apply Z.ltb_lt; lia).
      cbn [negb].
      repeat split; try lia.
    + cbn [app decode_uvarint_raw length].
      destruct fuel_pred as [| fuel_pred2].
      * simpl in Hval.
        lia.
      * assert (Hpow : Z.pow 128 (Z.of_nat (S (S fuel_pred2))) =
                       128 * Z.pow 128 (Z.of_nat (S fuel_pred2))).
        { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
        assert (Hq_bound : 0 <= value / 128 < Z.pow 128 (Z.of_nat (S fuel_pred2))).
        {
          split.
          - apply Z.div_pos; lia.
          - apply Z.div_lt_upper_bound; lia.
        }
        assert (Hq_pos : 0 < value / 128).
        {
          pose proof (Z.div_mod value 128 ltac:(lia)) as Hdm.
          pose proof (Z.mod_pos_bound value 128 ltac:(lia)).
          lia.
        }
        pose proof (IH (value / 128) trailing Hq_bound ltac:(lia))
          as (Hdec & Hlength & Hlast).
        pose proof (Z.mod_pos_bound value 128 ltac:(lia)) as Hmod.
        replace ((0 <=? 128 + value mod 128) && (128 + value mod 128 <? 256))%bool
          with true by
          (symmetry;
           apply andb_true_iff;
           split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        replace (128 + value mod 128 <? 128) with false
          by (symmetry; apply Z.ltb_ge; lia).
        rewrite Hdec.
        cbn [negb].
        repeat split.
        -- f_equal.
           f_equal.
           pose proof (Z.div_mod value 128 ltac:(lia)) as Hdm.
           lia.
        -- lia.
        -- lia.
        -- intro Hgt.
           cbn [length].
           destruct (length (encode_uvarint_fuel (S fuel_pred2) (value / 128))) eqn:Hl.
           ++ lia.
           ++ cbn [Nat.sub nth].
              destruct n as [| n_pred].
              ** assert (Hvq_small : value / 128 < 128).
                 {
                   destruct (Z.lt_ge_cases (value / 128) 128) as [Hlt | Hge];
                     [exact Hlt |].
                   cbn [encode_uvarint_fuel] in Hl.
                   replace (value / 128 <? 128) with false in Hl
                     by (symmetry; apply Z.ltb_ge; exact Hge).
                   cbn [length] in Hl.
                   destruct (encode_uvarint_fuel fuel_pred2 (value / 128 / 128)) eqn:He2.
                   - destruct fuel_pred2; cbn [encode_uvarint_fuel] in He2;
                       try discriminate.
                     destruct (value / 128 / 128 <? 128); discriminate.
                   - cbn [length] in Hl.
                     lia.
                 }
                 cbn [encode_uvarint_fuel].
                 replace (value / 128 <? 128) with true
                   by (symmetry; apply Z.ltb_lt; exact Hvq_small).
                 cbn [app nth].
                 lia.
              ** rewrite ?Nat.sub_0_r.
                 replace (S n_pred) with (S (S n_pred) - 1)%nat by lia.
                 apply Hlast.
                 lia.
Qed.

(**
  [decode_encode_uvarint_prefix] proves that [decode_uvarint_canon] exactly recovers any
  uint64 encoded by [encode_uvarint], regardless of trailing bytes.

  Takes [value] ([Z]) which lies in [0, 2^64).
  Takes [trailing] ([list Z]) which holds arbitrary bytes after the varint.
*)
Theorem decode_encode_uvarint_prefix : forall value trailing,
  0 <= value < u64_mod ->
  decode_uvarint_canon (encode_uvarint value ++ trailing) =
  Some (value, length (encode_uvarint value)).
Proof.
  intros value trailing Hval.
  unfold decode_uvarint_canon, encode_uvarint.
  assert (Hpow : 0 <= value < Z.pow 128 (Z.of_nat 10)).
  { unfold u64_mod in Hval. simpl. lia. }
  pose proof (encode_uvarint_fuel_spec 10 value trailing Hpow ltac:(lia))
    as (Hdec & Hlength & Hlast).
  rewrite Hdec.
  replace (value <? u64_mod) with true by (symmetry; apply Z.ltb_lt; lia).
  cbn [andb].
  destruct (Nat.leb_spec (length (encode_uvarint_fuel 10 value)) 1) as [Hle | Hgt].
  - cbn [orb].
    reflexivity.
  - cbn [orb].
    assert (Hnz : nth (length (encode_uvarint_fuel 10 value) - 1)%nat
                    (encode_uvarint_fuel 10 value ++ trailing) 0 <> 0).
    { apply Hlast. lia. }
    replace (nth (length (encode_uvarint_fuel 10 value) - 1)%nat
               (encode_uvarint_fuel 10 value ++ trailing) 0 =? 0) with false
      by (symmetry; apply Z.eqb_neq; exact Hnz).
    reflexivity.
Qed.

(**
  [encode_suffix_len] models [appendSuffixLength] in [zstd/frontcode.go]: values below
  255 encode as one byte; values >= 255 encode as [0xFF] followed by the canonical
  uvarint of [suffix_length - 255].

  Takes [suffix_length] ([Z]) which is the non-negative suffix length.
*)
Definition encode_suffix_len (suffix_length : Z) : list Z :=
  if suffix_length <? 255
  then [suffix_length]
  else 255 :: encode_uvarint (suffix_length - 255).

(**
  [decode_suffix_len] models the inline-and-escaped suffix length decoder of
  [scanSuffixLengths] / [decodeEscapedSuffixLength].

  Takes [bytes] ([list Z]) which holds the encoded length stream.
  Takes [max_length] ([Z]) which caps the accepted suffix length.
*)
Definition decode_suffix_len (bytes : list Z) (max_length : Z)
    : option (Z * nat) :=
  match bytes with
  | [] => None
  | byte_value :: rest =>
      if negb ((0 <=? byte_value) && (byte_value <? 256)) then None
      else if byte_value <? 255 then
        if byte_value <=? max_length then Some (byte_value, 1%nat) else None
      else
        match decode_uvarint_canon rest with
        | None => None
        | Some (extra, consumed) =>
            if (extra <=? max_length) && (255 <=? max_length - extra)
            then Some (255 + extra, S consumed)
            else None
        end
  end.

(**
  [decode_encode_suffix_len_prefix] proves exact round-trip decoding of any valid suffix
  length [0 <= suffix_length <= max_length] with [suffix_length < 2^64].

  Takes [suffix_length] ([Z]) which is the encoded suffix length.
  Takes [max_length] ([Z]) which is the decoder cap.
  Takes [trailing] ([list Z]) which holds arbitrary bytes following the length.
*)
Theorem decode_encode_suffix_len_prefix :
  forall suffix_length max_length trailing,
  0 <= suffix_length <= max_length ->
  suffix_length < u64_mod ->
  decode_suffix_len (encode_suffix_len suffix_length ++ trailing) max_length =
  Some (suffix_length, length (encode_suffix_len suffix_length)).
Proof.
  intros suffix_length max_length trailing Hlength H64.
  unfold decode_suffix_len, encode_suffix_len.
  destruct (Z.ltb_spec suffix_length 255) as [Hinline | Hesc].
  - cbn [app length].
    replace ((0 <=? suffix_length) && (suffix_length <? 256))%bool with true by
      (symmetry;
       apply andb_true_iff;
       split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    replace (suffix_length <? 255) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (suffix_length <=? max_length) with true
      by (symmetry; apply Z.leb_le; lia).
    cbn [negb].
    reflexivity.
  - cbn [app length].
    replace ((0 <=? 255) && (255 <? 256))%bool with true by reflexivity.
    replace (255 <? 255) with false by reflexivity.
    cbn [negb].
    rewrite decode_encode_uvarint_prefix by lia.
    replace (suffix_length - 255 <=? max_length) with true
      by (symmetry; apply Z.leb_le; lia).
    replace (255 <=? max_length - (suffix_length - 255)) with true
      by (symmetry; apply Z.leb_le; lia).
    cbn [andb].
    f_equal.
    f_equal.
    lia.
Qed.

(**
  [encode_suffix_len_prefix_free] proves that the escaped-varint suffix-length encoding
  is prefix-free and therefore injective on arbitrary streams.

  Takes [first_length] ([Z]) which is the first encoded suffix length.
  Takes [second_length] ([Z]) which is the second encoded suffix length.
  Takes [first_rest] ([list Z]) which follows the first encoding.
  Takes [second_rest] ([list Z]) which follows the second encoding.
*)
Theorem encode_suffix_len_prefix_free :
  forall first_length second_length first_rest second_rest,
  0 <= first_length < u64_mod ->
  0 <= second_length < u64_mod ->
  encode_suffix_len first_length ++ first_rest =
    encode_suffix_len second_length ++ second_rest ->
  first_length = second_length /\ first_rest = second_rest.
Proof.
  intros first_length second_length first_rest second_rest Hfirst Hsecond Heq.
  set (bound := Z.max first_length second_length).
  pose proof (decode_encode_suffix_len_prefix first_length bound first_rest
    ltac:(unfold bound; lia) ltac:(lia)) as Hda.
  pose proof (decode_encode_suffix_len_prefix second_length bound second_rest
    ltac:(unfold bound; lia) ltac:(lia)) as Hdb.
  rewrite Heq in Hda.
  rewrite Hdb in Hda.
  injection Hda as Hab Hlength.
  subst second_length.
  apply app_inv_head in Heq.
  split; [reflexivity | exact Heq].
Qed.

(**
  [set_nth] replaces [index] in [buffer] with [byte_value].

  Takes [buffer] ([list Z]) which is the byte buffer.
  Takes [index] ([nat]) which is the zero-based position to update.
  Takes [byte_value] ([Z]) which is the replacement byte value.
*)
Fixpoint set_nth (buffer : list Z) (index : nat) (byte_value : Z) : list Z :=
  match buffer, index with
  | [], _ => []
  | _ :: rest, 0%nat => byte_value :: rest
  | head :: rest, S prior => head :: set_nth rest prior byte_value
  end.

(**
  [set_nth_length] proves [set_nth] preserves buffer length.

  Takes [buffer] ([list Z]) which is the byte buffer.
  Takes [index] ([nat]) which is the updated position.
  Takes [byte_value] ([Z]) which is the replacement byte value.
*)
Lemma set_nth_length : forall buffer index byte_value,
  length (set_nth buffer index byte_value) = length buffer.
Proof.
  induction buffer as [| head rest IH]; intros index byte_value.
  - reflexivity.
  - destruct index as [| prior].
    + reflexivity.
    + simpl.
      rewrite IH.
      reflexivity.
Qed.

(**
  [set_nth_same] proves reading back the updated index yields [byte_value].

  Takes [buffer] ([list Z]) which is the byte buffer.
  Takes [index] ([nat]) which is the updated position.
  Takes [byte_value] ([Z]) which is the replacement byte value.
*)
Lemma set_nth_same : forall buffer index byte_value,
  (index < length buffer)%nat ->
  nth index (set_nth buffer index byte_value) 0 = byte_value.
Proof.
  induction buffer as [| head rest IH]; intros index byte_value Hindex.
  - simpl in Hindex.
    lia.
  - destruct index as [| prior].
    + reflexivity.
    + simpl in Hindex.
      simpl.
      apply IH.
      lia.
Qed.

(**
  [set_nth_other] proves positions different from [target_index] are untouched by
  [set_nth].

  Takes [buffer] ([list Z]) which is the byte buffer.
  Takes [target_index] ([nat]) which is the updated position.
  Takes [read_index] ([nat]) which is the queried position.
  Takes [byte_value] ([Z]) which is the replacement byte value.
*)
Lemma set_nth_other : forall buffer target_index read_index byte_value,
  target_index <> read_index ->
  nth read_index (set_nth buffer target_index byte_value) 0 =
    nth read_index buffer 0.
Proof.
  induction buffer as [| head rest IH];
    intros target_index read_index byte_value Hneq.
  - reflexivity.
  - destruct target_index as [| target_pred]; destruct read_index as [| read_pred].
    + contradiction.
    + reflexivity.
    + reflexivity.
    + simpl.
      apply IH.
      lia.
Qed.

(**
  [compact_nibble_loop] models the descending in-place compaction loop of
  [compactFrontCodedToNibble] in [zstd/frontcode.go:298-300] for indices [index] down to
  [1].

  Takes [buffer] ([list Z]) which holds the mode-4 section buffer.
  Takes [start] ([nat]) which locates the mode byte.
  Takes [count] ([nat]) which counts the strings in the slab.
  Takes [index] ([nat]) which is the descending loop counter.
*)
Fixpoint compact_nibble_loop (buffer : list Z) (start count index : nat)
    : list Z :=
  match index with
  | 0%nat => buffer
  | S index_pred =>
      let packed :=
        (nth (start + S index_pred)%nat buffer 0) * 16 +
        nth (start + count + S index_pred)%nat buffer 0 in
      let next_buffer := set_nth buffer (start + 1 + S index_pred)%nat packed in
      compact_nibble_loop next_buffer start count index_pred
  end.

(**
  [compact_nibble_cursor_dominance] proves the read/write dominance invariants for
  [compactFrontCodedToNibble]: 1. In the descending loop ([1 <= index < count]), the LCP
  read index is strictly below the write index, and the length read index is strictly
  above every write index ([start + 1 + index <= start + count]). 2. In the trailing
  suffix copy, the read cursor [start + 2 * count + offset] dominates the write cursor
  [start + 1 + count + offset] for all [offset].

  Takes [start] ([nat]) which locates the mode byte.
  Takes [count] ([nat]) which counts the strings in the slab.
  Takes [index] ([nat]) which is the descending loop counter.
  Takes [offset] ([nat]) which is the suffix copy byte offset.
*)
Theorem compact_nibble_cursor_dominance : forall start count index offset,
  (1 <= count)%nat ->
  (1 <= index < count)%nat ->
  (start + index < start + 1 + index)%nat /\
  (start + 1 + index <= start + count)%nat /\
  (start + count < start + count + index)%nat /\
  (start + 1 + count + offset <= start + 2 * count + offset)%nat.
Proof.
  intros start count index offset Hcount Hindex.
  lia.
Qed.

(**
  [compact_nibble_loop_length] proves the descending compaction loop preserves buffer
  length.

  Takes [index] ([nat]) which is the descending loop counter.
  Takes [buffer] ([list Z]) which holds the section buffer.
  Takes [start] ([nat]) which locates the mode byte.
  Takes [count] ([nat]) which counts the strings in the slab.
*)
Lemma compact_nibble_loop_length : forall index buffer start count,
  length (compact_nibble_loop buffer start count index) = length buffer.
Proof.
  induction index as [| index_pred IH]; intros buffer start count.
  - reflexivity.
  - simpl.
    rewrite IH, set_nth_length.
    reflexivity.
Qed.

(**
  [compact_nibble_loop_spec] proves the exact post-state of the descending compaction
  loop at every buffer index [position]:
  - indices in [start + 2, start + 1 + index] hold the packed nibble bytes computed from
  the original LCP and length tables;
  - all other indices remain equal to the original [buffer].

  Takes [index] ([nat]) which is the descending loop counter.
  Takes [buffer] ([list Z]) which holds the section buffer.
  Takes [start] ([nat]) which locates the mode byte.
  Takes [count] ([nat]) which counts the strings in the slab.
  Takes [position] ([nat]) which selects the queried buffer offset.
*)
Theorem compact_nibble_loop_spec : forall index buffer start count position,
  (index < count)%nat ->
  (start + 2 * count <= length buffer)%nat ->
  nth position (compact_nibble_loop buffer start count index) 0 =
  if ((start + 2 <=? position) && (position <=? start + 1 + index))%nat
  then
    nth (position - 1)%nat buffer 0 * 16 +
    nth (position - 1 + count)%nat buffer 0
  else nth position buffer 0.
Proof.
  induction index as [| index_pred IH]; intros buffer start count position Hindex Hlength.
  - simpl.
    destruct (Nat.leb_spec (start + 2) position);
    destruct (Nat.leb_spec position (start + 1 + 0));
    simpl; try reflexivity; lia.
  - cbn [compact_nibble_loop].
    set (packed := nth (start + S index_pred)%nat buffer 0 * 16 +
                   nth (start + count + S index_pred)%nat buffer 0).
    set (next_buffer := set_nth buffer (start + 1 + S index_pred)%nat packed).
    rewrite IH by (unfold next_buffer; rewrite ?set_nth_length; lia).
    destruct (Nat.eq_dec position (start + 1 + S index_pred)%nat) as [Heq | Hneq].
    + subst position.
      replace ((start + 2 <=? start + 1 + S index_pred) &&
               (start + 1 + S index_pred <=? start + 1 + index_pred))%nat
        with false
        by (destruct (Nat.leb_spec (start + 2) (start + 1 + S index_pred));
            destruct (Nat.leb_spec (start + 1 + S index_pred) (start + 1 + index_pred));
            simpl; try reflexivity; lia).
      replace ((start + 2 <=? start + 1 + S index_pred) &&
               (start + 1 + S index_pred <=? start + 1 + S index_pred))%nat
        with true by
        (symmetry;
         apply andb_true_iff;
         split; apply Nat.leb_le; lia).
      unfold next_buffer.
      rewrite set_nth_same by lia.
      unfold packed.
      replace (start + 1 + S index_pred - 1)%nat with (start + S index_pred)%nat by lia.
      replace (start + S index_pred + count)%nat
        with (start + count + S index_pred)%nat by lia.
      reflexivity.
    + destruct (Nat.leb_spec (start + 2) position) as [Hlo | Hnlo];
      destruct (Nat.leb_spec position (start + 1 + index_pred)) as [Hhi | Hnhi]; simpl.
      * replace (position <=? start + 1 + S index_pred)%nat with true
          by (symmetry; apply Nat.leb_le; lia).
        unfold next_buffer.
        rewrite !set_nth_other by lia.
        reflexivity.
      * replace (position <=? start + 1 + S index_pred)%nat with false
          by (symmetry; apply Nat.leb_gt; lia).
        unfold next_buffer.
        rewrite set_nth_other by lia.
        reflexivity.
      * unfold next_buffer.
        rewrite set_nth_other by lia.
        reflexivity.
      * unfold next_buffer.
        rewrite set_nth_other by lia.
        reflexivity.
Qed.

(**
  [compact_nibble] models the complete [compactFrontCodedToNibble] transform: rewrite
  mode byte to 5, run the descending nibble packing loop, write the first length byte,
  and shift the suffix payload left by [count - 1] bytes.

  Takes [buffer] ([list Z]) which holds the mode-4 buffer.
  Takes [start] ([nat]) which locates the mode byte.
  Takes [count] ([nat]) which counts the strings in the slab.
*)
Definition compact_nibble (buffer : list Z) (start count : nat) : list Z :=
  let step0 := set_nth buffer start 5 in
  let first_length := nth (start + count)%nat step0 0 in
  let step1 := compact_nibble_loop step0 start count (count - 1) in
  let step2 := set_nth step1 (start + 1)%nat first_length in
  firstn (start + 1 + count) step2 ++ skipn (start + 2 * count) step2.

(**
  [compact_nibble_exact] proves that in-place compaction on a valid mode-4 buffer
  produces the exact mode-5 representation without corrupting any byte.

  Takes [prefix_bytes] ([list Z]) which precedes the mode byte.
  Takes [prefix_lengths] ([list Z]) which holds the [count - 1] LCP bytes.
  Takes [suffix_lengths] ([list Z]) which holds the [count] suffix-length bytes.
  Takes [suffix_bytes] ([list Z]) which holds the trailing suffix payload.
*)
Theorem compact_nibble_exact :
  forall prefix_bytes prefix_lengths suffix_lengths suffix_bytes,
  (1 <= length suffix_lengths)%nat ->
  length prefix_lengths = (length suffix_lengths - 1)%nat ->
  compact_nibble
    (prefix_bytes ++ [4] ++ prefix_lengths ++ suffix_lengths ++ suffix_bytes)
    (length prefix_bytes) (length suffix_lengths) =
  prefix_bytes ++ [5] ++ [nth 0 suffix_lengths 0] ++
    map
      (fun index =>
        nth (index - 1)%nat prefix_lengths 0 * 16 + nth index suffix_lengths 0)
      (seq 1 (length suffix_lengths - 1)) ++
    suffix_bytes.
Proof.
  intros prefix_bytes prefix_lengths suffix_lengths suffix_bytes Hcount Hlcp.
  set (start := length prefix_bytes).
  set (count := length suffix_lengths).
  set (original :=
    prefix_bytes ++ [4] ++ prefix_lengths ++ suffix_lengths ++ suffix_bytes).
  assert (Horig_len : length original = (start + 2 * count + length suffix_bytes)%nat).
  { unfold original, start, count. rewrite !length_app. simpl. lia. }
  unfold compact_nibble.
  fold start count original.
  set (step0 := set_nth original start 5).
  set (step1 := compact_nibble_loop step0 start count (count - 1)).
  set (step2 := set_nth step1 (start + 1)%nat (nth (start + count)%nat step0 0)).
  assert (Hstep0_len : length step0 = length original)
    by (unfold step0; apply set_nth_length).
  assert (Hstep1_len : length step1 = length original).
  { unfold step1. rewrite compact_nibble_loop_length. exact Hstep0_len. }
  assert (Hstep2_len : length step2 = length original)
    by (unfold step2; rewrite set_nth_length; exact Hstep1_len).
  assert (Horig_pref : forall offset,
    (offset < start)%nat -> nth offset original 0 = nth offset prefix_bytes 0).
  { intros offset Hoffset. unfold original. rewrite app_nth1 by exact Hoffset. reflexivity. }
  assert (Horig_lcp : forall offset,
    (offset < count - 1)%nat ->
    nth (start + 1 + offset)%nat original 0 = nth offset prefix_lengths 0).
  {
    intros offset Hoffset.
    unfold original.
    rewrite app_nth2 by (unfold start; lia).
    replace (start + 1 + offset - length prefix_bytes)%nat with (S offset)
      by (unfold start; lia).
    simpl.
    rewrite app_nth1 by lia.
    reflexivity.
  }
  assert (Horig_len_at : forall offset,
    (offset < count)%nat ->
    nth (start + count + offset)%nat original 0 = nth offset suffix_lengths 0).
  {
    intros offset Hoffset.
    unfold original.
    rewrite app_nth2 by (unfold start; lia).
    replace (start + count + offset - length prefix_bytes)%nat
      with (S (count - 1 + offset)) by (unfold start; lia).
    simpl.
    rewrite app_nth2 by lia.
    replace (count - 1 + offset - length prefix_lengths)%nat with offset by lia.
    rewrite app_nth1 by exact Hoffset.
    reflexivity.
  }
  assert (Horig_suff : forall offset,
    nth (start + 2 * count + offset)%nat original 0 = nth offset suffix_bytes 0).
  {
    intro offset.
    unfold original.
    rewrite app_nth2 by (unfold start; lia).
    replace (start + 2 * count + offset - length prefix_bytes)%nat
      with (S ((count - 1) + count + offset)) by (unfold start; lia).
    simpl.
    rewrite app_nth2 by lia.
    replace (count - 1 + count + offset - length prefix_lengths)%nat
      with (count + offset)%nat by lia.
    rewrite app_nth2 by lia.
    replace (count + offset - length suffix_lengths)%nat with offset
      by (unfold count; lia).
    reflexivity.
  }
  set (expected :=
    prefix_bytes ++ [5] ++ [nth 0 suffix_lengths 0] ++
    map
      (fun index =>
        nth (index - 1)%nat prefix_lengths 0 * 16 + nth index suffix_lengths 0)
      (seq 1 (count - 1)) ++
    suffix_bytes).
  assert (Hexp_len : length expected = (start + 1 + count + length suffix_bytes)%nat).
  { unfold expected, start, count. rewrite !length_app, length_map, length_seq. simpl. lia. }
  assert (Hlhs_len :
    length (firstn (start + 1 + count) step2 ++ skipn (start + 2 * count) step2) =
    (start + 1 + count + length suffix_bytes)%nat).
  { rewrite length_app, length_firstn, length_skipn, Hstep2_len, Horig_len. lia. }
  apply nth_ext with (d := 0) (d' := 0); [lia |].
  intros position Hpos.
  rewrite Hlhs_len in Hpos.
  destruct (Nat.lt_ge_cases position (start + 1 + count)) as [Hhead | Htail].
  - rewrite app_nth1 by (rewrite length_firstn, Hstep2_len, Horig_len; lia).
    rewrite nth_firstn.
    replace (position <? start + 1 + count)%nat with true
      by (symmetry; apply Nat.ltb_lt; exact Hhead).
    destruct (Nat.lt_ge_cases position start) as [Hp_pref | Hp_ge_start].
    + unfold step2.
      rewrite set_nth_other by lia.
      unfold step1.
      rewrite compact_nibble_loop_spec by lia.
      replace ((start + 2 <=? position) && (position <=? start + 1 + (count - 1)))%nat
        with false
        by (destruct (Nat.leb_spec (start + 2) position); simpl; try reflexivity; lia).
      unfold step0.
      rewrite set_nth_other by lia.
      rewrite Horig_pref by exact Hp_pref.
      unfold expected.
      rewrite app_nth1 by (unfold start in Hp_pref; exact Hp_pref).
      reflexivity.
    + destruct (Nat.eq_dec position start) as [-> | Hneq_start].
      * unfold step2.
        rewrite set_nth_other by lia.
        unfold step1.
        rewrite compact_nibble_loop_spec by lia.
        replace ((start + 2 <=? start) && (start <=? start + 1 + (count - 1)))%nat
          with false
          by (destruct (Nat.leb_spec (start + 2) start); simpl; try reflexivity; lia).
        unfold step0.
        rewrite set_nth_same by lia.
        unfold expected.
        rewrite app_nth2 by (unfold start; lia).
        replace (start - length prefix_bytes)%nat with 0%nat by (unfold start; lia).
        reflexivity.
      * destruct (Nat.eq_dec position (start + 1)%nat) as [-> | Hneq_s1].
        -- unfold step2.
           rewrite set_nth_same by lia.
           unfold step0.
           rewrite set_nth_other by lia.
           replace (start + count)%nat with (start + count + 0)%nat by lia.
           rewrite Horig_len_at by lia.
           unfold expected.
           rewrite app_nth2 by (unfold start; lia).
           replace (start + 1 - length prefix_bytes)%nat with 1%nat
             by (unfold start; lia).
           reflexivity.
        -- unfold step2.
           rewrite set_nth_other by lia.
           unfold step1.
           rewrite compact_nibble_loop_spec by lia.
           replace ((start + 2 <=? position) &&
                    (position <=? start + 1 + (count - 1)))%nat with true by
             (symmetry;
              apply andb_true_iff;
              split; apply Nat.leb_le; lia).
           unfold step0.
           rewrite !set_nth_other by lia.
           set (entry_index := (position - start - 1)%nat).
           assert (Hidx_b : (1 <= entry_index < count)%nat)
             by (unfold entry_index; lia).
           replace (position - 1)%nat with (start + 1 + (entry_index - 1))%nat
             by (unfold entry_index; lia).
           rewrite Horig_lcp by lia.
           replace (start + 1 + (entry_index - 1) + count)%nat
             with (start + count + entry_index)%nat by lia.
           rewrite Horig_len_at by lia.
           unfold expected.
           rewrite app_nth2 by (unfold start; lia).
           replace (position - length prefix_bytes)%nat
             with (S (S (entry_index - 1))) by (unfold start, entry_index; lia).
           simpl.
           rewrite app_nth1 by (rewrite length_map, length_seq; lia).
           rewrite nth_map_seq by lia.
           replace (1 + (entry_index - 1))%nat with entry_index by lia.
           reflexivity.
  - rewrite app_nth2 by (rewrite length_firstn, Hstep2_len, Horig_len; lia).
    rewrite length_firstn, Hstep2_len, Horig_len.
    replace (Nat.min (start + 1 + count) (start + 2 * count + length suffix_bytes))
      with (start + 1 + count)%nat by lia.
    set (tail_offset := (position - (start + 1 + count))%nat).
    rewrite nth_skipn.
    unfold step2.
    rewrite set_nth_other by lia.
    unfold step1.
    rewrite compact_nibble_loop_spec by lia.
    replace ((start + 2 <=? start + 2 * count + tail_offset) &&
             (start + 2 * count + tail_offset <=? start + 1 + (count - 1)))%nat
      with false
      by (destruct (Nat.leb_spec (start + 2) (start + 2 * count + tail_offset));
          destruct (Nat.leb_spec (start + 2 * count + tail_offset)
                      (start + 1 + (count - 1)));
          simpl; try reflexivity; lia).
    unfold step0.
    rewrite set_nth_other by lia.
    rewrite Horig_suff.
    unfold expected.
    rewrite app_nth2 by (unfold start; lia).
    replace (position - length prefix_bytes)%nat
      with (S (S (count - 1 + tail_offset))) by (unfold start, tail_offset; lia).
    simpl.
    rewrite app_nth2 by (rewrite length_map, length_seq; lia).
    rewrite length_map, length_seq.
    replace (count - 1 + tail_offset - (count - 1))%nat with tail_offset by lia.
    reflexivity.
Qed.

(**
  [front_code_fits_spec] models [frontCodeFits] in [zstd/frontcode.go:762-771].

  Takes [data_pos] ([Z]) which is the write cursor in destination data.
  Takes [expected_data] ([Z]) which is the total destination data length.
  Takes [prefix] ([Z]) which is the shared prefix byte count.
  Takes [suffix_pos] ([Z]) which is the read cursor in suffix data.
  Takes [suffix_total] ([Z]) which is the total suffix data length.
  Takes [suffix_len] ([Z]) which is the suffix byte count to copy.
*)
Definition front_code_fits_spec
    (data_pos expected_data prefix suffix_pos suffix_total suffix_len : Z)
    : bool :=
  let remaining := expected_data - data_pos in
  (prefix <=? remaining) && (suffix_len <=? remaining - prefix) &&
  (suffix_len <=? suffix_total - suffix_pos).

(**
  [hostile_front_code_step_safe] proves that when [front_code_fits_spec] passes and
  [prefix <= previous_length] (the check enforced on hostile streams in both
  [reconstructStringSlabTyped] and [reconstructStringSlabNibbleTyped]), every read and
  write slice stays strictly in bounds and the prefix source range never overlaps the
  newly written string range.

  Takes [previous_start] ([Z]) which is the start offset of the prior string.
  Takes [previous_length] ([Z]) which is the byte length of the prior string.
  Takes [data_pos] ([Z]) which is the write cursor in destination data.
  Takes [expected_data] ([Z]) which is the total destination buffer length.
  Takes [prefix] ([Z]) which is the shared prefix byte count.
  Takes [suffix_pos] ([Z]) which is the read cursor in suffix data.
  Takes [suffix_total] ([Z]) which is the total suffix buffer length.
  Takes [suffix_len] ([Z]) which is the suffix byte count to copy.
*)
Theorem hostile_front_code_step_safe :
  forall previous_start previous_length data_pos expected_data
    prefix suffix_pos suffix_total suffix_len,
  0 <= previous_start ->
  0 <= previous_length ->
  previous_start + previous_length <= data_pos ->
  data_pos <= expected_data ->
  0 <= prefix <= previous_length ->
  0 <= suffix_pos <= suffix_total ->
  0 <= suffix_len ->
  front_code_fits_spec data_pos expected_data prefix
    suffix_pos suffix_total suffix_len = true ->
  previous_start + prefix <= data_pos /\
  data_pos + prefix + suffix_len <= expected_data /\
  suffix_pos + suffix_len <= suffix_total.
Proof.
  intros previous_start previous_length data_pos expected_data
    prefix suffix_pos suffix_total suffix_len
    Hps Hpl Horder Hdp Hpr Hsp Hsl Hfits.
  unfold front_code_fits_spec in Hfits.
  apply andb_true_iff in Hfits as [H12 H3].
  apply andb_true_iff in H12 as [H1 H2].
  apply Z.leb_le in H1.
  apply Z.leb_le in H2.
  apply Z.leb_le in H3.
  lia.
Qed.

(**
  [front_code_decode_strings] reconstructs a list of byte strings from a list of
  [(prefix_length, suffix_bytes)] pairs starting from [previous].

  Takes [previous] ([list Z]) which is the preceding reconstructed string.
  Takes [entries] ([list (nat * list Z)]) which holds each [(prefix, suffix)].
*)
Fixpoint front_code_decode_strings (previous : list Z)
    (entries : list (nat * list Z)) : option (list (list Z)) :=
  match entries with
  | [] => Some []
  | (prefix_length, suffix_bytes) :: rest =>
      if (prefix_length <=? length previous)%nat then
        let current := firstn prefix_length previous ++ suffix_bytes in
        match front_code_decode_strings current rest with
        | None => None
        | Some tail => Some (current :: tail)
        end
      else None
  end.

(**
  [valid_front_code_entries] asserts that each entry [(prefix_length, suffix_bytes)]
  splits the corresponding string into a valid prefix of the previous string followed by
  [suffix_bytes].
*)
Inductive valid_front_code_entries
    : list Z -> list (list Z) -> list (nat * list Z) -> Prop :=
  (**
    [VFC_Nil] validates an empty entry sequence against an empty string list.
  *)
  | VFC_Nil : forall previous, valid_front_code_entries previous [] []
  (**
    [VFC_Cons] validates one [(prefix_length, suffix_bytes)] pair and advances the
    running previous string.
  *)
  | VFC_Cons :
      forall previous current rest prefix_length suffix_bytes entries,
      (prefix_length <= length previous)%nat ->
      current = firstn prefix_length previous ++ suffix_bytes ->
      valid_front_code_entries current rest entries ->
      valid_front_code_entries previous (current :: rest)
        ((prefix_length, suffix_bytes) :: entries).

(**
  [front_code_roundtrip] proves that decoding any valid front-coded stream (whether mode
  4 or mode 5) recovers the exact original list of strings.

  Takes [previous] ([list Z]) which is the initial predecessor string.
  Takes [strings] ([list (list Z)]) which holds the original byte strings.
  Takes [entries] ([list (nat * list Z)]) which holds the encoded entries.
*)
Theorem front_code_roundtrip : forall previous strings entries,
  valid_front_code_entries previous strings entries ->
  front_code_decode_strings previous entries = Some strings.
Proof.
  intros previous strings entries Hval.
  induction Hval as [previous
                    | previous current rest prefix_length suffix_bytes entries
                      Hp Hs Hrest IH].
  - reflexivity.
  - simpl.
    replace (prefix_length <=? length previous)%nat with true
      by (symmetry; apply Nat.leb_le; exact Hp).
    rewrite <- Hs.
    rewrite IH.
    reflexivity.
Qed.

(**
  [pws1_magic] is the four-byte PWS1 marker ["PWS1"] in ASCII.
*)
Definition pws1_magic : list Z := [80; 87; 83; 49].

(**
  [list_z_eqb] decides equality of two byte lists.

  Takes [first_bytes] ([list Z]) which is the first byte list.
  Takes [second_bytes] ([list Z]) which is the second byte list.
*)
Fixpoint list_z_eqb (first_bytes second_bytes : list Z) : bool :=
  match first_bytes, second_bytes with
  | [], [] => true
  | first_head :: first_tail, second_head :: second_tail =>
      (first_head =? second_head) && list_z_eqb first_tail second_tail
  | _, _ => false
  end.

(**
  [starts_with_pws1] reports whether [stream] has at least 4 bytes and begins with
  [pws1_magic].

  Takes [stream] ([list Z]) which holds the decoded payload bytes.
*)
Definition starts_with_pws1 (stream : list Z) : bool :=
  (4 <=? length stream)%nat && list_z_eqb (firstn 4 stream) pws1_magic.

(**
  [fw_state] models [frameWriter] in [zstd/codec.go:308-326].
*)
Record fw_state : Type := mk_fw {
  (**
    [fw_data] holds the caller prefix followed by all decoded bytes accepted.
  *)
  fw_data : list Z;
  (**
    [fw_prefix] counts the caller prefix bytes preceding the decoded stream.
  *)
  fw_prefix : nat;
  (**
    [fw_remaining] counts the bytes that may still be appended.
  *)
  fw_remaining : Z;
  (**
    [fw_extra] counts the PWS1 overhead allowance granted only for PWS1 streams.
  *)
  fw_extra : Z;
  (**
    [fw_allow] stays true until 4 decoded bytes arrive and magic is checked.
  *)
  fw_allow : bool;
  (**
    [fw_exceeded] records a decompression-bomb limit violation.
  *)
  fw_exceeded : bool
}.

(**
  [fw_decoded] extracts the decoded stream bytes written after [fw_prefix].

  Takes [state] ([fw_state]) which is the current writer state.
*)
Definition fw_decoded (state : fw_state) : list Z :=
  skipn (fw_prefix state) (fw_data state).

(**
  [fw_detect_magic] models [frameWriter.detectShuffledMagic] in [zstd/codec.go:350-362].

  Takes [state] ([fw_state]) which is the writer state before writing [block].
  Takes [block] ([list Z]) which is the incoming chunk.
*)
Definition fw_detect_magic (state : fw_state) (block : list Z) : fw_state :=
  let decoded := fw_decoded state in
  if (length decoded + length block <? 4)%nat then state
  else
    let magic := firstn 4 (decoded ++ block) in
    let granted := list_z_eqb magic pws1_magic in
    mk_fw
      (fw_data state)
      (fw_prefix state)
      (if granted then fw_remaining state + fw_extra state else fw_remaining state)
      (fw_extra state)
      false
      (fw_exceeded state).

(**
  [fw_write] models [frameWriter.Write] in [zstd/codec.go:334-345].

  Takes [state] ([fw_state]) which is the current writer state.
  Takes [block] ([list Z]) which is the next decoded chunk.
*)
Definition fw_write (state : fw_state) (block : list Z) : fw_state :=
  let checked_state :=
    if fw_allow state && negb (length block =? 0)%nat
    then fw_detect_magic state block
    else state in
  if Z.of_nat (length block) >? fw_remaining checked_state then
    mk_fw (fw_data checked_state) (fw_prefix checked_state)
      (fw_remaining checked_state) (fw_extra checked_state)
      (fw_allow checked_state) true
  else
    mk_fw (fw_data checked_state ++ block) (fw_prefix checked_state)
      (fw_remaining checked_state - Z.of_nat (length block))
      (fw_extra checked_state) (fw_allow checked_state)
      (fw_exceeded checked_state).

(**
  [fw_run] streams a list of decoded chunks through [fw_write], stopping at the first
  chunk that sets [fw_exceeded = true] (matching [decoder.WriteTo]).

  Takes [state] ([fw_state]) which is the initial writer state.
  Takes [chunks] ([list (list Z)]) which supplies the chunk split.
*)
Fixpoint fw_run (state : fw_state) (chunks : list (list Z)) : fw_state :=
  match chunks with
  | [] => state
  | block :: rest =>
      let next_state := fw_write state block in
      if fw_exceeded next_state then next_state else fw_run next_state rest
  end.

(**
  [fw_budget] is the exact byte ceiling permitted for a decoded stream [stream] starting
  from initial budget [max_plain], PWS1 allowance [extra], and shuffle flag [allow].

  Takes [max_plain] ([Z]) which is the plain PWK1 byte limit.
  Takes [extra] ([Z]) which is the PWS1 overhead allowance.
  Takes [allow] ([bool]) which reports whether PWS1 framing is enabled.
  Takes [stream] ([list Z]) which is the concatenated decoded stream.
*)
Definition fw_budget (max_plain extra : Z) (allow : bool) (stream : list Z) : Z :=
  if allow && starts_with_pws1 stream then max_plain + extra else max_plain.

(**
  [fw_inv] captures the state invariant maintained across every accepted chunk write of
  [fw_run].

  Takes [caller_prefix] ([list Z]) which holds the pre-existing buffer prefix.
  Takes [max_plain] ([Z]) which is the plain PWK1 byte limit.
  Takes [extra] ([Z]) which is the PWS1 overhead allowance.
  Takes [allow_initial] ([bool]) which records whether PWS1 framing is enabled.
  Takes [state] ([fw_state]) which is the current writer state.
*)
Definition fw_inv (caller_prefix : list Z) (max_plain extra : Z)
    (allow_initial : bool) (state : fw_state) : Prop :=
  fw_prefix state = length caller_prefix /\
  firstn (length caller_prefix) (fw_data state) = caller_prefix /\
  (length caller_prefix <= length (fw_data state))%nat /\
  fw_extra state = extra /\
  0 <= fw_remaining state /\
  (if fw_allow state then
     allow_initial = true /\
     (length (fw_decoded state) < 4)%nat /\
     Z.of_nat (length (fw_decoded state)) + fw_remaining state = max_plain
   else
     (allow_initial = true -> (4 <= length (fw_decoded state))%nat) /\
     Z.of_nat (length (fw_decoded state)) + fw_remaining state =
       fw_budget max_plain extra allow_initial (fw_decoded state)).

(**
  [fw_inv_init] proves that the freshly initialised [frameWriter] in [decodeStream]
  satisfies [fw_inv].

  Takes [caller_prefix] ([list Z]) which holds the pre-existing buffer prefix.
  Takes [max_plain] ([Z]) which is the non-negative plain byte limit.
  Takes [extra] ([Z]) which is the non-negative PWS1 overhead allowance.
  Takes [allow_initial] ([bool]) which records whether PWS1 framing is enabled.
*)
Lemma fw_inv_init : forall caller_prefix max_plain extra allow_initial,
  0 <= max_plain ->
  0 <= extra ->
  fw_inv caller_prefix max_plain extra allow_initial
    (mk_fw caller_prefix (length caller_prefix) max_plain extra allow_initial false).
Proof.
  intros caller_prefix max_plain extra allow_initial Hmp Hex.
  unfold fw_inv, fw_decoded, fw_budget.
  simpl.
  rewrite firstn_all, skipn_all.
  simpl.
  repeat split; try lia.
  destruct allow_initial.
  - repeat split; lia.
  - split; [intro H; discriminate | simpl; lia].
Qed.

(**
  [firstn_4_app_left] proves that taking 4 elements from [prefix_list ++ suffix_list]
  depends only on [prefix_list] whenever [length prefix_list >= 4].

  Takes [Element] ([Type]) which is the list element type.
  Takes [prefix_list] ([list Element]) which has length at least 4.
  Takes [suffix_list] ([list Element]) which is appended after [prefix_list].
*)
Lemma firstn_4_app_left :
  forall (Element : Type) (prefix_list suffix_list : list Element),
  (4 <= length prefix_list)%nat ->
  firstn 4 (prefix_list ++ suffix_list) = firstn 4 prefix_list.
Proof.
  intros Element prefix_list suffix_list Hlength.
  rewrite firstn_app.
  replace (4 - length prefix_list)%nat with 0%nat by lia.
  simpl.
  rewrite app_nil_r.
  reflexivity.
Qed.

(**
  [fw_decoded_app] proves that appending [block] to [fw_data state] appends [block] to
  [fw_decoded state].

  Takes [state] ([fw_state]) which is the current writer state.
  Takes [block] ([list Z]) which is the appended chunk.
*)
Lemma fw_decoded_app : forall state block,
  (fw_prefix state <= length (fw_data state))%nat ->
  skipn (fw_prefix state) (fw_data state ++ block) = fw_decoded state ++ block.
Proof.
  intros state block Hle.
  unfold fw_decoded.
  rewrite skipn_app.
  replace (fw_prefix state - length (fw_data state))%nat with 0%nat by lia.
  reflexivity.
Qed.

(**
  [fw_budget_le_max] bounds [fw_budget] above by [max_plain + extra] (when [allow =
  true]) or [max_plain] (when [allow = false]).

  Takes [max_plain] ([Z]) which is the plain PWK1 byte limit.
  Takes [extra] ([Z]) which is the non-negative PWS1 overhead allowance.
  Takes [allow] ([bool]) which reports whether PWS1 framing is enabled.
  Takes [stream] ([list Z]) which is the decoded stream.
*)
Lemma fw_budget_le_max : forall max_plain extra allow stream,
  0 <= extra ->
  fw_budget max_plain extra allow stream <=
  max_plain + (if allow then extra else 0).
Proof.
  intros max_plain extra allow stream Hex.
  unfold fw_budget.
  destruct allow.
  - destruct (starts_with_pws1 stream); simpl; lia.
  - simpl; lia.
Qed.

(**
  [fw_budget_eq_ge4] proves that once a decoded prefix reaches 4 bytes, appending
  further chunks leaves [fw_budget] completely unchanged.

  Takes [max_plain] ([Z]) which is the plain PWK1 byte limit.
  Takes [extra] ([Z]) which is the PWS1 overhead allowance.
  Takes [allow] ([bool]) which reports whether PWS1 framing is enabled.
  Takes [prefix_bytes] ([list Z]) which has at least 4 bytes.
  Takes [suffix_bytes] ([list Z]) which holds the remaining stream bytes.
*)
Lemma fw_budget_eq_ge4 :
  forall max_plain extra allow prefix_bytes suffix_bytes,
  (4 <= length prefix_bytes)%nat ->
  fw_budget max_plain extra allow (prefix_bytes ++ suffix_bytes) =
  fw_budget max_plain extra allow prefix_bytes.
Proof.
  intros max_plain extra allow prefix_bytes suffix_bytes Hge4.
  unfold fw_budget, starts_with_pws1.
  destruct allow; [| reflexivity].
  rewrite length_app.
  replace (4 <=? length prefix_bytes + length suffix_bytes)%nat with true
    by (symmetry; apply Nat.leb_le; lia).
  replace (4 <=? length prefix_bytes)%nat with true
    by (symmetry; apply Nat.leb_le; exact Hge4).
  rewrite firstn_4_app_left by exact Hge4.
  reflexivity.
Qed.

(**
  [fw_budget_mono_prefix] proves that extending a stream can only increase [fw_budget]
  (never shrink it), because a 4-byte prefix is immutable once formed.

  Takes [max_plain] ([Z]) which is the plain PWK1 byte limit.
  Takes [extra] ([Z]) which is the non-negative PWS1 overhead allowance.
  Takes [allow] ([bool]) which reports whether PWS1 framing is enabled.
  Takes [prefix_bytes] ([list Z]) which holds the existing stream prefix.
  Takes [suffix_bytes] ([list Z]) which holds the appended bytes.
*)
Lemma fw_budget_mono_prefix :
  forall max_plain extra allow prefix_bytes suffix_bytes,
  0 <= extra ->
  fw_budget max_plain extra allow prefix_bytes <=
  fw_budget max_plain extra allow (prefix_bytes ++ suffix_bytes).
Proof.
  intros max_plain extra allow prefix_bytes suffix_bytes Hex.
  unfold fw_budget, starts_with_pws1.
  destruct allow; [| cbn [andb]; lia].
  cbn [andb].
  destruct (Nat.leb_spec 4 (length prefix_bytes)) as [Hge4 | Hlt4].
  - rewrite length_app.
    replace (4 <=? length prefix_bytes + length suffix_bytes)%nat with true
      by (symmetry; apply Nat.leb_le; lia).
    rewrite firstn_4_app_left by exact Hge4.
    cbn [andb].
    lia.
  - cbn [andb].
    destruct ((4 <=? length (prefix_bytes ++ suffix_bytes))%nat &&
              list_z_eqb (firstn 4 (prefix_bytes ++ suffix_bytes)) pws1_magic);
    lia.
Qed.

(**
  [fw_write_step] proves the exact single-chunk transition law for [fw_write]: either
  [block] overflows the true budget for [fw_decoded state ++ block] and sets
  [fw_exceeded = true] without mutating [fw_data], or [block] fits and [fw_inv] is
  preserved on [fw_decoded state ++ block].

  Takes [caller_prefix] ([list Z]) which holds the pre-existing buffer prefix.
  Takes [max_plain] ([Z]) which is the plain PWK1 byte limit.
  Takes [extra] ([Z]) which is the PWS1 overhead allowance.
  Takes [allow_initial] ([bool]) which records whether PWS1 framing is enabled.
  Takes [state] ([fw_state]) which satisfies [fw_inv] before the write.
  Takes [block] ([list Z]) which is the incoming decoded chunk.
*)
Lemma fw_write_step :
  forall caller_prefix max_plain extra allow_initial state block,
  0 <= max_plain ->
  0 <= extra ->
  fw_exceeded state = false ->
  fw_inv caller_prefix max_plain extra allow_initial state ->
  let next_state := fw_write state block in
  (fw_exceeded next_state = true /\
   fw_data next_state = fw_data state /\
   fw_prefix next_state = fw_prefix state /\
   Z.of_nat (length (fw_decoded state) + length block) >
     fw_budget max_plain extra allow_initial (fw_decoded state ++ block)) \/
  (fw_exceeded next_state = false /\
   fw_inv caller_prefix max_plain extra allow_initial next_state /\
   fw_decoded next_state = fw_decoded state ++ block /\
   Z.of_nat (length (fw_decoded next_state)) <=
     fw_budget max_plain extra allow_initial (fw_decoded next_state)).
Proof.
  intros caller_prefix max_plain extra allow_initial state block Hmp Hex Hne Hinv.
  destruct Hinv as (Hpref & Hfirst & Hle & Hext & Hrem & Hcase).
  simpl.
  unfold fw_write.
  set (checked_state :=
    if fw_allow state && negb (length block =? 0)%nat
    then fw_detect_magic state block
    else state).
  assert (Hst1_data : fw_data checked_state = fw_data state).
  {
    unfold checked_state, fw_detect_magic.
    destruct (fw_allow state && negb (length block =? 0)%nat); [| reflexivity].
    destruct (length (fw_decoded state) + length block <? 4)%nat; reflexivity.
  }
  assert (Hst1_pref : fw_prefix checked_state = fw_prefix state).
  {
    unfold checked_state, fw_detect_magic.
    destruct (fw_allow state && negb (length block =? 0)%nat); [| reflexivity].
    destruct (length (fw_decoded state) + length block <? 4)%nat; reflexivity.
  }
  assert (Hst1_ext : fw_extra checked_state = extra).
  {
    unfold checked_state, fw_detect_magic.
    destruct (fw_allow state && negb (length block =? 0)%nat); [| exact Hext].
    destruct (length (fw_decoded state) + length block <? 4)%nat; exact Hext.
  }
  assert (Hst1_ne : fw_exceeded checked_state = false).
  {
    unfold checked_state, fw_detect_magic.
    destruct (fw_allow state && negb (length block =? 0)%nat); [| exact Hne].
    destruct (length (fw_decoded state) + length block <? 4)%nat; exact Hne.
  }
  assert (Hst1_budget :
    Z.of_nat (length (fw_decoded state)) + fw_remaining checked_state =
      fw_budget max_plain extra allow_initial (fw_decoded state ++ block) /\
    (fw_allow checked_state = true ->
      allow_initial = true /\ (length (fw_decoded state) + length block < 4)%nat) /\
    (fw_allow checked_state = false ->
      allow_initial = true -> (4 <= length (fw_decoded state) + length block)%nat)).
  {
    unfold checked_state, fw_budget, starts_with_pws1.
    destruct (fw_allow state) eqn:Hallow.
    - destruct Hcase as (Ha0 & Hlt4 & Hsum).
      subst allow_initial.
      destruct (Nat.eqb_spec (length block) 0) as [Hb0 | Hbnz].
      + cbn [andb negb].
        rewrite length_app, Hb0, Nat.add_0_r.
        replace (4 <=? length (fw_decoded state))%nat with false
          by (symmetry; apply Nat.leb_gt; exact Hlt4).
        cbn [andb].
        repeat split; try lia; intros;
          try congruence; try lia.
      + cbn [andb negb].
        unfold fw_detect_magic.
        destruct (Nat.ltb_spec (length (fw_decoded state) + length block) 4)
          as [Hsum4 | Hge4].
        * cbn [andb fw_allow fw_remaining].
          rewrite length_app.
          replace (4 <=? length (fw_decoded state) + length block)%nat with false
            by (symmetry; apply Nat.leb_gt; exact Hsum4).
          cbn [andb].
          repeat split; try lia; intros;
            try congruence; try lia.
        * cbn [andb fw_allow fw_remaining].
          rewrite length_app.
          replace (4 <=? length (fw_decoded state) + length block)%nat with true
            by (symmetry; apply Nat.leb_le; exact Hge4).
          cbn [andb].
          destruct (list_z_eqb (firstn 4 (fw_decoded state ++ block)) pws1_magic);
            repeat split; try lia; intros;
            try congruence; try lia.
    - destruct Hcase as (Hge4_imp & Hsum).
      cbn [andb].
      destruct allow_initial eqn:Ha0.
      + specialize (Hge4_imp eq_refl).
        unfold fw_budget, starts_with_pws1 in Hsum.
        rewrite length_app.
        replace (4 <=? length (fw_decoded state) + length block)%nat with true
          by (symmetry; apply Nat.leb_le; lia).
        replace (4 <=? length (fw_decoded state))%nat with true in Hsum
          by (symmetry; apply Nat.leb_le; exact Hge4_imp).
        rewrite firstn_4_app_left by exact Hge4_imp.
        cbn [andb] in Hsum |- *.
        repeat split; try lia; intros;
          try congruence; lia.
      + unfold fw_budget in Hsum.
        cbn [andb] in Hsum |- *.
        repeat split; try lia; intros; congruence.
  }
  destruct Hst1_budget as (Hsum1 & Hallow_t & Hallow_f).
  destruct (Z.gtb_spec (Z.of_nat (length block)) (fw_remaining checked_state))
    as [Hgt | Hle_rem].
  - left.
    simpl.
    rewrite Hst1_data, Hst1_pref.
    repeat split; try reflexivity; lia.
  - right.
    simpl.
    assert (Hdec_new :
      fw_decoded (mk_fw (fw_data checked_state ++ block) (fw_prefix checked_state)
                   (fw_remaining checked_state - Z.of_nat (length block))
                   (fw_extra checked_state) (fw_allow checked_state)
                   (fw_exceeded checked_state)) =
      fw_decoded state ++ block).
    {
      unfold fw_decoded.
      simpl.
      rewrite Hst1_pref, Hst1_data.
      apply fw_decoded_app.
      lia.
    }
    split; [exact Hst1_ne | split; [| split; [exact Hdec_new |]]].
    + unfold fw_inv.
      rewrite Hdec_new.
      cbn [fw_prefix fw_data fw_extra fw_remaining fw_allow].
      rewrite Hst1_pref, Hst1_data, Hst1_ext.
      repeat split.
      * exact Hpref.
      * rewrite firstn_app.
        replace (length caller_prefix - length (fw_data state))%nat with 0%nat
          by lia.
        simpl.
        rewrite app_nil_r.
        exact Hfirst.
      * rewrite length_app.
        lia.
      * lia.
      * destruct (fw_allow checked_state) eqn:Ha1.
        -- destruct (Hallow_t eq_refl) as (Ha0 & Hlt4).
           subst allow_initial.
           rewrite length_app.
           unfold fw_budget, starts_with_pws1 in Hsum1.
           rewrite length_app in Hsum1.
           replace (4 <=? length (fw_decoded state) + length block)%nat
             with false in Hsum1
             by (symmetry; apply Nat.leb_gt; exact Hlt4).
           cbn [andb] in Hsum1.
           repeat split; lia.
        -- split.
           ++ intro Ha0.
              rewrite length_app.
              exact (Hallow_f eq_refl Ha0).
           ++ rewrite length_app.
              lia.
    + rewrite Hdec_new, length_app.
      lia.
Qed.

(**
  [fw_run_spec] lifts [fw_write_step] inductively across an arbitrary list of [chunks]:
  1. Regardless of chunking, the accepted decoded byte count never exceeds [fw_budget
  max_plain extra allow_initial (fw_decoded final_state)] (and hence never exceeds
  [max_plain + (if allow_initial then extra else 0)]). 2. If the full stream [fw_decoded
  state ++ concat chunks] fits inside its [fw_budget], [fw_run] succeeds ([fw_exceeded =
  false]) with exact decoded bytes [fw_decoded state ++ concat chunks] and exact
  remaining budget. 3. If the full stream exceeds its [fw_budget], [fw_run] rejects it
  with [fw_exceeded = true].

  Takes [chunks] ([list (list Z)]) which supplies the chunk split.
  Takes [caller_prefix] ([list Z]) which holds the pre-existing buffer prefix.
  Takes [max_plain] ([Z]) which is the plain PWK1 byte limit.
  Takes [extra] ([Z]) which is the PWS1 overhead allowance.
  Takes [allow_initial] ([bool]) which records whether PWS1 framing is enabled.
  Takes [state] ([fw_state]) which satisfies [fw_inv] before streaming.
*)
Lemma fw_run_spec :
  forall chunks caller_prefix max_plain extra allow_initial state,
  0 <= max_plain ->
  0 <= extra ->
  fw_exceeded state = false ->
  fw_inv caller_prefix max_plain extra allow_initial state ->
  let final_state := fw_run state chunks in
  Z.of_nat (length (fw_decoded final_state)) <=
    fw_budget max_plain extra allow_initial (fw_decoded final_state) /\
  (4 <= max_plain ->
   Z.of_nat (length (fw_decoded state ++ concat chunks)) <=
     fw_budget max_plain extra allow_initial (fw_decoded state ++ concat chunks) ->
   fw_exceeded final_state = false /\
   fw_decoded final_state = fw_decoded state ++ concat chunks /\
   fw_remaining final_state =
     fw_budget max_plain extra allow_initial (fw_decoded state ++ concat chunks) -
     Z.of_nat (length (fw_decoded state ++ concat chunks))) /\
  (Z.of_nat (length (fw_decoded state ++ concat chunks)) >
     fw_budget max_plain extra allow_initial (fw_decoded state ++ concat chunks) ->
   fw_exceeded final_state = true).
Proof.
  induction chunks as [| block rest IH];
    intros caller_prefix max_plain extra allow_initial state Hmp Hex Hne Hinv.
  - simpl.
    rewrite app_nil_r.
    destruct Hinv as (Hpref & Hfirst & Hle & Hext & Hrem & Hcase).
    assert (Hsum_eq : Z.of_nat (length (fw_decoded state)) + fw_remaining state =
                      fw_budget max_plain extra allow_initial (fw_decoded state)).
    {
      destruct (fw_allow state) eqn:Ha.
      - destruct Hcase as (Ha0 & Hlt4 & Hsum).
        subst allow_initial.
        unfold fw_budget, starts_with_pws1.
        replace (4 <=? length (fw_decoded state))%nat with false
          by (symmetry; apply Nat.leb_gt; exact Hlt4).
        simpl.
        exact Hsum.
      - exact (proj2 Hcase).
    }
    split; [lia | split].
    + intros _ Hfit.
      split; [exact Hne | split; [reflexivity | lia]].
    + intro Hov.
      lia.
  - simpl.
    pose proof (fw_write_step caller_prefix max_plain extra allow_initial
      state block Hmp Hex Hne Hinv) as Hstep.
    set (next_state := fw_write state block) in *.
    destruct Hstep as [(Hex1 & Hd1 & Hp1 & Hov1) | (Hne1 & Hinv1 & Hdec1 & Hcap1)].
    + rewrite Hex1.
      assert (Hdec_eq : fw_decoded next_state = fw_decoded state).
      { unfold fw_decoded. rewrite Hp1, Hd1. reflexivity. }
      assert (Hcap0 : Z.of_nat (length (fw_decoded state)) <=
                      fw_budget max_plain extra allow_initial (fw_decoded state)).
      {
        destruct Hinv as (_ & _ & _ & _ & Hrem & Hcase).
        destruct (fw_allow state).
        - destruct Hcase as (Ha0 & Hlt4 & Hsum).
          subst allow_initial.
          unfold fw_budget, starts_with_pws1.
          replace (4 <=? length (fw_decoded state))%nat with false
            by (symmetry; apply Nat.leb_gt; exact Hlt4).
          simpl.
          lia.
        - destruct Hcase as (_ & Hsum).
          lia.
      }
      split; [| split].
      * rewrite Hdec_eq.
        exact Hcap0.
      * intros Hmp4 Hfit.
        exfalso.
        assert (Hge4 : (4 <= length (fw_decoded state ++ block))%nat).
        {
          rewrite length_app.
          assert (Hbl : max_plain <=
            fw_budget max_plain extra allow_initial (fw_decoded state ++ block)).
          {
            unfold fw_budget.
            destruct (allow_initial && starts_with_pws1 (fw_decoded state ++ block));
              lia.
          }
          lia.
        }
        pose proof (fw_budget_eq_ge4 max_plain extra allow_initial
          (fw_decoded state ++ block) (concat rest) Hge4) as Heq_b.
        rewrite <- app_assoc in Heq_b.
        rewrite Heq_b in Hfit.
        rewrite !length_app in Hfit.
        lia.
      * intros _.
        exact Hex1.
    + rewrite Hne1.
      pose proof (IH caller_prefix max_plain extra allow_initial next_state
        Hmp Hex Hne1 Hinv1) as (Hcap_end & Hfit_end & Hov_end).
      rewrite Hdec1, <- app_assoc in Hfit_end, Hov_end.
      exact (conj Hcap_end (conj Hfit_end Hov_end)).
Qed.

(**
  [fw_run_bomb_cap] proves the chunk-invariant decompression-bomb safety cap for
  [frameWriter]: across any arbitrary chunk split [chunks], the total number of decoded
  bytes appended to [fw_data] never exceeds [max_plain] (for plain codecs) or [max_plain
  + extra] (for shuffled codecs), and for any non-PWS1 stream never exceeds [max_plain].

  Takes [caller_prefix] ([list Z]) which holds the pre-existing buffer prefix.
  Takes [max_plain] ([Z]) which is the non-negative plain PWK1 byte limit.
  Takes [extra] ([Z]) which is the non-negative PWS1 overhead allowance.
  Takes [allow_initial] ([bool]) which records whether PWS1 framing is enabled.
  Takes [chunks] ([list (list Z)]) which supplies the arbitrary chunk split.
*)
Theorem fw_run_bomb_cap :
  forall caller_prefix max_plain extra allow_initial chunks,
  0 <= max_plain ->
  0 <= extra ->
  let initial_state :=
    mk_fw caller_prefix (length caller_prefix) max_plain extra allow_initial false in
  let final_state := fw_run initial_state chunks in
  Z.of_nat (length (fw_decoded final_state)) <=
    fw_budget max_plain extra allow_initial (fw_decoded final_state) /\
  Z.of_nat (length (fw_decoded final_state)) <=
    max_plain + (if allow_initial then extra else 0).
Proof.
  intros caller_prefix max_plain extra allow_initial chunks Hmp Hex
    initial_state final_state.
  pose proof (fw_run_spec chunks caller_prefix max_plain extra allow_initial
    initial_state Hmp Hex eq_refl
    (fw_inv_init caller_prefix max_plain extra allow_initial Hmp Hex))
    as (Hcap & _ & _).
  fold final_state in Hcap.
  split.
  - exact Hcap.
  - eapply Z.le_trans; [exact Hcap | apply fw_budget_le_max; exact Hex].
Qed.

(**
  [fw_run_chunk_invariant] proves that for any two arbitrary chunkings [first_chunks]
  and [second_chunks] of the same decoded stream, if the stream fits within its
  [fw_budget], both runs succeed and produce identical decoded bytes and identical
  remaining budget; and if it exceeds [fw_budget], both runs reject with [fw_exceeded =
  true].

  Takes [caller_prefix] ([list Z]) which holds the pre-existing buffer prefix.
  Takes [max_plain] ([Z]) which is the plain PWK1 byte limit (at least 4).
  Takes [extra] ([Z]) which is the non-negative PWS1 overhead allowance.
  Takes [allow_initial] ([bool]) which records whether PWS1 framing is enabled.
  Takes [first_chunks] ([list (list Z)]) which is the first chunk split.
  Takes [second_chunks] ([list (list Z)]) which is the second chunk split.
*)
Theorem fw_run_chunk_invariant :
  forall caller_prefix max_plain extra allow_initial first_chunks second_chunks,
  4 <= max_plain ->
  0 <= extra ->
  concat first_chunks = concat second_chunks ->
  let initial_state :=
    mk_fw caller_prefix (length caller_prefix) max_plain extra allow_initial false in
  let first_result := fw_run initial_state first_chunks in
  let second_result := fw_run initial_state second_chunks in
  fw_exceeded first_result = fw_exceeded second_result /\
  (fw_exceeded first_result = false ->
    fw_decoded first_result = fw_decoded second_result /\
    fw_remaining first_result = fw_remaining second_result).
Proof.
  intros caller_prefix max_plain extra allow_initial first_chunks second_chunks
    Hmp Hex Hcat initial_state first_result second_result.
  assert (Hmp0 : 0 <= max_plain) by lia.
  pose proof (fw_inv_init caller_prefix max_plain extra allow_initial Hmp0 Hex)
    as Hinit.
  pose proof (fw_run_spec first_chunks caller_prefix max_plain extra allow_initial
    initial_state Hmp0 Hex eq_refl Hinit) as (_ & Hfit1 & Hov1).
  pose proof (fw_run_spec second_chunks caller_prefix max_plain extra allow_initial
    initial_state Hmp0 Hex eq_refl Hinit) as (_ & Hfit2 & Hov2).
  fold first_result in Hfit1, Hov1.
  fold second_result in Hfit2, Hov2.
  assert (Hdec0 : fw_decoded initial_state = []).
  { unfold initial_state, fw_decoded. simpl. apply skipn_all. }
  rewrite Hdec0 in Hfit1, Hov1, Hfit2, Hov2.
  simpl in Hfit1, Hov1, Hfit2, Hov2.
  rewrite Hcat in Hfit1, Hov1.
  destruct (Z.le_gt_cases (Z.of_nat (length (concat second_chunks)))
              (fw_budget max_plain extra allow_initial (concat second_chunks)))
    as [Hle | Hgt].
  - destruct (Hfit1 Hmp Hle) as (He1 & Hd1 & Hr1).
    destruct (Hfit2 Hmp Hle) as (He2 & Hd2 & Hr2).
    split.
    + rewrite He1, He2.
      reflexivity.
    + intros _.
      rewrite Hd1, Hd2, Hr1, Hr2.
      split; reflexivity.
  - assert (Hgt' : Z.of_nat (length (concat second_chunks)) >
                   fw_budget max_plain extra allow_initial (concat second_chunks))
      by lia.
    rewrite (Hov1 Hgt'), (Hov2 Hgt').
    split; [reflexivity | intro Hc; discriminate].
Qed.

(**
  [align8] rounds a non-negative byte [offset] up to the next multiple of 8, matching
  [wire.Align8].

  Takes [offset] ([Z]) which is the byte offset.
*)
Definition align8 (offset : Z) : Z := ((offset + 7) / 8) * 8.

(**
  [align8_ge] proves that [align8 offset >= offset] for all [offset >= 0].

  Takes [offset] ([Z]) which is the non-negative byte offset.
*)
Lemma align8_ge : forall offset,
  0 <= offset ->
  offset <= align8 offset.
Proof.
  intros offset Hoffset.
  unfold align8.
  pose proof (Z.div_mod (offset + 7) 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (offset + 7) 8 ltac:(lia)) as Hmod.
  lia.
Qed.

(**
  [pws1_dir_valid] models the inductive placement check of [validateShuffledDirectory] in
  [zstd/shuffle.go] and [wire.CheckSectionDescriptor] in [wire/section_check.go] on a list
  of [(section_id, offset, byte_length)] section descriptors.
*)
Inductive pws1_dir_valid : Z -> Z -> Z -> list (Z * Z * Z) -> Prop :=
  (**
    [PWS1_Dir_Nil] validates the end of the directory when the aligned cursor matches
    [total_length].
  *)
  | PWS1_Dir_Nil : forall cursor min_id total_length,
      0 <= cursor ->
      align8 cursor = total_length ->
      pws1_dir_valid cursor min_id total_length []
  (**
    [PWS1_Dir_Cons] validates one aligned, strictly ordered, in-bounds section
    descriptor and advances [cursor] and [min_id].
  *)
  | PWS1_Dir_Cons :
      forall cursor min_id total_length section_id offset byte_length rest,
      0 <= cursor ->
      min_id <= section_id ->
      0 <= byte_length ->
      offset = align8 cursor ->
      offset <= total_length ->
      byte_length <= total_length - offset ->
      pws1_dir_valid (offset + byte_length) (section_id + 1) total_length rest ->
      pws1_dir_valid cursor min_id total_length
        ((section_id, offset, byte_length) :: rest).

(**
  [pws1_dir_bounded_and_ordered] proves that every section in a validated PWS1 directory
  has [cursor <= offset], [offset + byte_length <= total_length], strictly increasing
  section IDs, and non-overlapping byte ranges inside [[cursor, total_length]].

  Takes [cursor] ([Z]) which is the starting aligned byte cursor.
  Takes [min_id] ([Z]) which is the minimum allowed section identifier.
  Takes [total_length] ([Z]) which is the total PWS1 frame length.
  Takes [sections] ([list (Z * Z * Z)]) which holds the validated descriptors.
*)
Theorem pws1_dir_bounded_and_ordered :
  forall cursor min_id total_length sections,
  pws1_dir_valid cursor min_id total_length sections ->
  Forall (fun entry => let '(section_id, offset, byte_length) := entry in
    min_id <= section_id /\ cursor <= offset /\
    offset + byte_length <= total_length) sections /\
  (forall first_index second_index first_section second_section,
    (first_index < second_index < length sections)%nat ->
    nth_error sections first_index = Some first_section ->
    nth_error sections second_index = Some second_section ->
    let '(first_id, first_offset, first_length) := first_section in
    let '(second_id, second_offset, _) := second_section in
    first_id < second_id /\ first_offset + first_length <= second_offset).
Proof.
  intros cursor min_id total_length sections Hval.
  induction Hval as [cursor min_id total_length Hc Hal
                    | cursor min_id total_length section_id offset byte_length rest
                      Hc Hsid Hlength Hoffset Hofle Hlenle Hrest IH].
  - split.
    + constructor.
    + intros first_index second_index first_section second_section Hij _ _.
      simpl in Hij.
      lia.
  - destruct IH as (Hall_rest & Hord_rest).
    assert (Hcoff : cursor <= offset).
    { rewrite Hoffset. apply align8_ge. exact Hc. }
    split.
    + constructor.
      * lia.
      * eapply Forall_impl; [| exact Hall_rest].
        intros [[next_id next_offset] next_length] (H1 & H2 & H3).
        lia.
    + intros first_index second_index first_section second_section Hij Hs1 Hs2.
      destruct first_index as [| first_pred];
      destruct second_index as [| second_pred]; try lia.
      * simpl in Hs1, Hs2.
        injection Hs1 as <-.
        apply nth_error_In in Hs2.
        rewrite Forall_forall in Hall_rest.
        specialize (Hall_rest second_section Hs2).
        destruct second_section as [[second_id second_offset] second_length].
        lia.
      * simpl in Hs1, Hs2, Hij.
        apply (Hord_rest first_pred second_pred first_section second_section
          ltac:(lia) Hs1 Hs2).
Qed.
