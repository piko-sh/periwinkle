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
  [delta_encode_app] decomposes [delta_encode_mod256] across list concatenation,
  propagating the last raw byte of [prefix] as the carry.

  Takes [prefix] ([list Z]) which is the leading byte slice.
  Takes [suffix] ([list Z]) which is the trailing byte slice.
  Takes [previous] ([Z]) which is the initial carry byte.
*)
Lemma delta_encode_app : forall prefix suffix previous,
  delta_encode_mod256 previous (prefix ++ suffix) =
  delta_encode_mod256 previous prefix ++
  delta_encode_mod256 (last prefix previous) suffix.
Proof.
  induction prefix as [|head tail IH]; intros suffix previous; cbn.
  - reflexivity.
  - f_equal.
    destruct tail as [|second rest].
    + reflexivity.
    + rewrite (IH suffix head).
      f_equal.
      rewrite (last_indep (second :: rest) head previous) by discriminate.
      reflexivity.
Qed.

(**
  [delta_decode_app] decomposes [delta_decode_mod256] across list concatenation,
  propagating the last decoded byte of [prefix].

  Takes [prefix] ([list Z]) which is the leading delta slice.
  Takes [suffix] ([list Z]) which is the trailing delta slice.
  Takes [previous] ([Z]) which is the initial carry byte.
*)
Lemma delta_decode_app : forall prefix suffix previous,
  delta_decode_mod256 previous (prefix ++ suffix) =
  delta_decode_mod256 previous prefix ++
  delta_decode_mod256 (last (delta_decode_mod256 previous prefix) previous)
                      suffix.
Proof.
  induction prefix as [|head tail IH]; intros suffix previous; cbn.
  - reflexivity.
  - f_equal.
    destruct tail as [|second rest].
    + reflexivity.
    + rewrite (IH suffix (byte_add previous head)).
      f_equal.
      rewrite (last_indep
                 (delta_decode_mod256 (byte_add previous head) (second :: rest))
                 (byte_add previous head) previous) by discriminate.
      cbn [delta_decode_mod256 last].
      reflexivity.
Qed.

(**
  [delta_decode_length] proves [delta_decode_mod256] preserves list length.

  Takes [deltas] ([list Z]) which is the delta list.
  Takes [previous] ([Z]) which is the initial carry byte.
*)
Lemma delta_decode_length : forall deltas previous,
  length (delta_decode_mod256 previous deltas) = length deltas.
Proof.
  induction deltas as [|head tail IH]; intro previous; cbn; [reflexivity |].
  f_equal.
  apply IH.
Qed.

(**
  [last_eq_nth] relates [last] to [nth (count - 1)] on any non-empty list.

  Takes [count] ([nat]) which is the positive list length.
  Takes [bytes] ([list Z]) which is the list.
  Takes [fallback] ([Z]) which is the default value.
*)
Lemma last_eq_nth : forall count (bytes : list Z) fallback,
  (0 < count)%nat ->
  length bytes = count ->
  last bytes fallback = nth (count - 1) bytes fallback.
Proof.
  induction count as [|count IH]; intros bytes fallback Hpos Hlength; [lia |].
  destruct bytes as [|first [|second rest]].
  - cbn in Hlength.
    lia.
  - cbn in Hlength.
    assert (Hcount : count = 0%nat) by lia.
    subst.
    reflexivity.
  - change (last (first :: second :: rest) fallback)
      with (last (second :: rest) fallback).
    cbn [length] in Hlength.
    replace (S count - 1)%nat with (S (count - 1))%nat by lia.
    change (nth (S (count - 1)) (first :: second :: rest) fallback)
      with (nth (count - 1) (second :: rest) fallback).
    apply IH; [lia | cbn; lia].
Qed.

(**
  [shift_in_prev] models [VPALIGNR $15] and [VEXT $15]: shifts [previous] into lane 0
  and lane [i] into lane [i + 1], dropping the final byte.

  Takes [previous] ([Z]) which is the carry byte from the preceding block.
  Takes [block] ([list Z]) which is the current byte block.
*)
Definition shift_in_prev (previous : Z) (block : list Z) : list Z :=
  firstn (length block) (previous :: block).

(**
  [simd_encode_block] models [VPSUBB] and [VSUB] on a block shifted by [shift_in_prev].

  Takes [previous] ([Z]) which is the carry byte from the preceding block.
  Takes [block] ([list Z]) which is the current byte block.
*)
Definition simd_encode_block (previous : Z) (block : list Z) : list Z :=
  map2 byte_sub block (shift_in_prev previous block).

(**
  [simd_encode_block_eq_scalar] proves [simd_encode_block] equals [delta_encode_mod256]
  for any block length.

  Takes [previous] ([Z]) which is the carry byte.
  Takes [block] ([list Z]) which is the current byte block.
*)
Theorem simd_encode_block_eq_scalar : forall previous block,
  simd_encode_block previous block = delta_encode_mod256 previous block.
Proof.
  intros previous block.
  unfold simd_encode_block, shift_in_prev.
  revert previous.
  induction block as [|head tail IH]; intro previous; cbn.
  - reflexivity.
  - f_equal.
    apply IH.
Qed.

(**
  [delta_encode_neon_loop] models [deltaEncodeNEON]: processes [blocks] full 16-byte
  chunks with [VEXT $15] + [VSUB], carrying lane 15 of the raw input.

  Takes [blocks] ([nat]) which counts 16-byte iterations.
  Takes [previous] ([Z]) which is the carry byte (initially 0).
  Takes [bytes] ([list Z]) which holds the remaining bytes.
*)
Fixpoint delta_encode_neon_loop
  (blocks : nat) (previous : Z) (bytes : list Z) : list Z :=
  match blocks with
  | O => []
  | S remaining =>
      let block := firstn 16 bytes in
      let next_previous := nth 15 block 0 in
      simd_encode_block previous block ++
      delta_encode_neon_loop remaining next_previous (skipn 16 bytes)
  end.

(**
  [deltaEncodeNEON_equiv] proves [deltaEncodeNEON] equals [delta_encode_mod256 0] on any
  [16 * blocks]-byte input.

  Takes [blocks] ([nat]) which counts 16-byte blocks.
  Takes [bytes] ([list Z]) which holds [16 * blocks] input bytes.
*)
Theorem deltaEncodeNEON_equiv : forall blocks bytes,
  length bytes = (16 * blocks)%nat ->
  delta_encode_neon_loop blocks 0 bytes = delta_encode_mod256 0 bytes.
Proof.
  assert (Hgen : forall blocks previous bytes,
    length bytes = (16 * blocks)%nat ->
    delta_encode_neon_loop blocks previous bytes =
    delta_encode_mod256 previous bytes).
  { induction blocks as [|blocks IH]; intros previous bytes Hlength.
    - destruct bytes; [reflexivity | cbn in Hlength; lia].
    - cbn [delta_encode_neon_loop].
      rewrite simd_encode_block_eq_scalar.
      assert (Hblk : length (firstn 16 bytes) = 16%nat)
        by (rewrite length_firstn; lia).
      assert (Hrem : length (skipn 16 bytes) = (16 * blocks)%nat)
        by (rewrite length_skipn; lia).
      replace (delta_encode_mod256 previous bytes)
        with (delta_encode_mod256 previous (firstn 16 bytes ++ skipn 16 bytes))
        by (rewrite firstn_skipn; reflexivity).
      rewrite delta_encode_app.
      f_equal.
      rewrite (last_eq_nth 16 (firstn 16 bytes) previous) by lia.
      rewrite (nth_indep (firstn 16 bytes) previous 0) by lia.
      apply IH.
      exact Hrem. }
  intros blocks bytes Hlength.
  apply Hgen.
  exact Hlength.
Qed.

(**
  [neon_decode_block] models one 16-byte iteration of [deltaDecodeNEON]: four
  [VEXT]+[VADD] Hillis-Steele steps followed by adding the broadcast carry [V3].

  Takes [carry] ([Z]) which is the preceding block's final decoded byte.
  Takes [block] ([list Z]) which is the 16-byte delta block.
*)
Definition neon_decode_block (carry : Z) (block : list Z) : list Z :=
  map (byte_add carry) (hillis_steele_16 block).

(**
  [neon_decode_block_eq_scalar] proves one 16-byte NEON decode block equals
  [delta_decode_mod256 carry block].

  Takes [carry] ([Z]) which is the carry byte.
  Takes [block] ([list Z]) which is a 16-byte delta block.
*)
Theorem neon_decode_block_eq_scalar : forall carry block,
  length block = 16%nat ->
  neon_decode_block carry block = delta_decode_mod256 carry block.
Proof.
  intros carry block Hlength.
  unfold neon_decode_block.
  rewrite hillis_steele_16_eq_prefix_sum by exact Hlength.
  symmetry.
  apply delta_decode_block_eq_prefix.
Qed.

(**
  [delta_decode_neon_loop] models [deltaDecodeNEON]: processes [blocks] full 16-byte
  chunks, updating [carry] to lane 15 of the decoded block via [VDUP V0.B[15], V3.B16].

  Takes [blocks] ([nat]) which counts 16-byte iterations.
  Takes [carry] ([Z]) which is the carry byte (initially 0).
  Takes [deltas] ([list Z]) which holds the delta bytes.
*)
Fixpoint delta_decode_neon_loop
  (blocks : nat) (carry : Z) (deltas : list Z) : list Z :=
  match blocks with
  | O => []
  | S remaining =>
      let block := firstn 16 deltas in
      let decoded := neon_decode_block carry block in
      let next_carry := nth 15 decoded 0 in
      decoded ++ delta_decode_neon_loop remaining next_carry (skipn 16 deltas)
  end.

(**
  [deltaDecodeNEON_equiv] proves [deltaDecodeNEON] equals [delta_decode_mod256 0] on any
  [16 * blocks]-byte input.

  Takes [blocks] ([nat]) which counts 16-byte blocks.
  Takes [deltas] ([list Z]) which holds [16 * blocks] delta bytes.
*)
Theorem deltaDecodeNEON_equiv : forall blocks deltas,
  length deltas = (16 * blocks)%nat ->
  delta_decode_neon_loop blocks 0 deltas = delta_decode_mod256 0 deltas.
Proof.
  assert (Hgen : forall blocks carry deltas,
    length deltas = (16 * blocks)%nat ->
    delta_decode_neon_loop blocks carry deltas =
    delta_decode_mod256 carry deltas).
  { induction blocks as [|blocks IH]; intros carry deltas Hlength.
    - destruct deltas; [reflexivity | cbn in Hlength; lia].
    - cbn [delta_decode_neon_loop].
      assert (Hblk : length (firstn 16 deltas) = 16%nat)
        by (rewrite length_firstn; lia).
      assert (Hrem : length (skipn 16 deltas) = (16 * blocks)%nat)
        by (rewrite length_skipn; lia).
      rewrite neon_decode_block_eq_scalar by exact Hblk.
      replace (delta_decode_mod256 carry deltas)
        with (delta_decode_mod256 carry (firstn 16 deltas ++ skipn 16 deltas))
        by (rewrite firstn_skipn; reflexivity).
      rewrite delta_decode_app.
      f_equal.
      assert (Hout_len :
        length (delta_decode_mod256 carry (firstn 16 deltas)) = 16%nat)
        by (rewrite delta_decode_length; exact Hblk).
      rewrite (last_eq_nth 16 (delta_decode_mod256 carry (firstn 16 deltas)) carry)
        by lia.
      rewrite (nth_indep (delta_decode_mod256 carry (firstn 16 deltas)) carry 0)
        by lia.
      apply IH.
      exact Hrem. }
  intros blocks deltas Hlength.
  apply Hgen.
  exact Hlength.
Qed.

(**
  [delta_encode_avx2_loop] models the 32-byte [loop32] plus optional 16-byte [tail16] of
  [deltaEncodeAVX2].

  Takes [blocks32] ([nat]) which counts 32-byte iterations.
  Takes [has_tail16] ([bool]) which selects the optional 16-byte tail.
  Takes [previous] ([Z]) which is the carry byte (initially 0).
  Takes [bytes] ([list Z]) which holds the input bytes.
*)
Fixpoint delta_encode_avx2_loop
  (blocks32 : nat) (has_tail16 : bool) (previous : Z) (bytes : list Z) : list Z :=
  match blocks32 with
  | O =>
      if has_tail16 then simd_encode_block previous (firstn 16 bytes) else []
  | S remaining =>
      let block := firstn 32 bytes in
      let next_previous := nth 31 block 0 in
      simd_encode_block previous block ++
      delta_encode_avx2_loop remaining has_tail16 next_previous (skipn 32 bytes)
  end.

(**
  [deltaEncodeAVX2_equiv] proves [deltaEncodeAVX2] equals [delta_encode_mod256 0] for
  any length matching [32 * blocks32 + (if has_tail16 then 16 else 0)].

  Takes [blocks32] ([nat]) which counts 32-byte blocks.
  Takes [has_tail16] ([bool]) which selects the optional 16-byte tail.
  Takes [bytes] ([list Z]) which holds the input bytes.
*)
Theorem deltaEncodeAVX2_equiv :
  forall (blocks32 : nat) (has_tail16 : bool) (bytes : list Z),
  length bytes = (32 * blocks32 + if has_tail16 then 16 else 0)%nat ->
  delta_encode_avx2_loop blocks32 has_tail16 0 bytes =
  delta_encode_mod256 0 bytes.
Proof.
  assert (Hgen :
    forall (blocks32 : nat) (has_tail16 : bool) (previous : Z) (bytes : list Z),
    length bytes = (32 * blocks32 + if has_tail16 then 16 else 0)%nat ->
    delta_encode_avx2_loop blocks32 has_tail16 previous bytes =
    delta_encode_mod256 previous bytes).
  { induction blocks32 as [|blocks32 IH]; intros has_tail16 previous bytes Hlength.
    - cbn [delta_encode_avx2_loop].
      destruct has_tail16.
      + rewrite simd_encode_block_eq_scalar.
        rewrite firstn_all2 by lia.
        reflexivity.
      + destruct bytes; [reflexivity | cbn in Hlength; lia].
    - cbn [delta_encode_avx2_loop].
      rewrite simd_encode_block_eq_scalar.
      assert (Hblk : length (firstn 32 bytes) = 32%nat)
        by (rewrite length_firstn; lia).
      assert (Hrem : length (skipn 32 bytes) =
                     (32 * blocks32 + if has_tail16 then 16 else 0)%nat)
        by (rewrite length_skipn; lia).
      replace (delta_encode_mod256 previous bytes)
        with (delta_encode_mod256 previous (firstn 32 bytes ++ skipn 32 bytes))
        by (rewrite firstn_skipn; reflexivity).
      rewrite delta_encode_app.
      f_equal.
      rewrite (last_eq_nth 32 (firstn 32 bytes) previous) by lia.
      rewrite (nth_indep (firstn 32 bytes) previous 0) by lia.
      apply IH.
      exact Hrem. }
  intros blocks32 has_tail16 bytes Hlength.
  apply Hgen.
  exact Hlength.
Qed.

(**
  [avx2_decode_block32] models one 32-byte iteration of [deltaDecodeAVX2]: two-lane
  16-byte Hillis-Steele plus cross-lane carry ([hillis_steele_32]) followed by [VPADDB
  Y4, Y0, Y0].

  Takes [carry] ([Z]) which is the preceding block's final decoded byte.
  Takes [block] ([list Z]) which is the 32-byte delta block.
*)
Definition avx2_decode_block32 (carry : Z) (block : list Z) : list Z :=
  map (byte_add carry) (hillis_steele_32 block).

(**
  [avx2_decode_block32_eq_scalar] proves one 32-byte AVX2 decode block equals
  [delta_decode_mod256 carry block].

  Takes [carry] ([Z]) which is the carry byte.
  Takes [block] ([list Z]) which is a 32-byte delta block.
*)
Theorem avx2_decode_block32_eq_scalar : forall carry block,
  length block = 32%nat ->
  avx2_decode_block32 carry block = delta_decode_mod256 carry block.
Proof.
  intros carry block Hlength.
  unfold avx2_decode_block32.
  rewrite hillis_steele_32_eq_prefix_sum by exact Hlength.
  symmetry.
  apply delta_decode_block_eq_prefix.
Qed.

(**
  [delta_decode_avx2_loop] models the 32-byte [loop32] plus optional 16-byte [tail16] of
  [deltaDecodeAVX2], updating [carry] to lane 31 via [VPSHUFB] + [VPERM2I128 $0x11].

  Takes [blocks32] ([nat]) which counts 32-byte iterations.
  Takes [has_tail16] ([bool]) which selects the optional 16-byte tail.
  Takes [carry] ([Z]) which is the carry byte (initially 0).
  Takes [deltas] ([list Z]) which holds the delta bytes.
*)
Fixpoint delta_decode_avx2_loop
  (blocks32 : nat) (has_tail16 : bool) (carry : Z) (deltas : list Z) : list Z :=
  match blocks32 with
  | O =>
      if has_tail16 then neon_decode_block carry (firstn 16 deltas) else []
  | S remaining =>
      let block := firstn 32 deltas in
      let decoded := avx2_decode_block32 carry block in
      let next_carry := nth 31 decoded 0 in
      decoded ++
      delta_decode_avx2_loop remaining has_tail16 next_carry (skipn 32 deltas)
  end.

(**
  [deltaDecodeAVX2_equiv] proves [deltaDecodeAVX2] equals [delta_decode_mod256 0] for
  any length matching [32 * blocks32 + (if has_tail16 then 16 else 0)].

  Takes [blocks32] ([nat]) which counts 32-byte blocks.
  Takes [has_tail16] ([bool]) which selects the optional 16-byte tail.
  Takes [deltas] ([list Z]) which holds the delta bytes.
*)
Theorem deltaDecodeAVX2_equiv :
  forall (blocks32 : nat) (has_tail16 : bool) (deltas : list Z),
  length deltas = (32 * blocks32 + if has_tail16 then 16 else 0)%nat ->
  delta_decode_avx2_loop blocks32 has_tail16 0 deltas =
  delta_decode_mod256 0 deltas.
Proof.
  assert (Hgen :
    forall (blocks32 : nat) (has_tail16 : bool) (carry : Z) (deltas : list Z),
    length deltas = (32 * blocks32 + if has_tail16 then 16 else 0)%nat ->
    delta_decode_avx2_loop blocks32 has_tail16 carry deltas =
    delta_decode_mod256 carry deltas).
  { induction blocks32 as [|blocks32 IH]; intros has_tail16 carry deltas Hlength.
    - cbn [delta_decode_avx2_loop].
      destruct has_tail16.
      + rewrite firstn_all2 by lia.
        apply neon_decode_block_eq_scalar.
        lia.
      + destruct deltas; [reflexivity | cbn in Hlength; lia].
    - cbn [delta_decode_avx2_loop].
      assert (Hblk : length (firstn 32 deltas) = 32%nat)
        by (rewrite length_firstn; lia).
      assert (Hrem : length (skipn 32 deltas) =
                     (32 * blocks32 + if has_tail16 then 16 else 0)%nat)
        by (rewrite length_skipn; lia).
      rewrite avx2_decode_block32_eq_scalar by exact Hblk.
      replace (delta_decode_mod256 carry deltas)
        with (delta_decode_mod256 carry (firstn 32 deltas ++ skipn 32 deltas))
        by (rewrite firstn_skipn; reflexivity).
      rewrite delta_decode_app.
      f_equal.
      assert (Hout_len :
        length (delta_decode_mod256 carry (firstn 32 deltas)) = 32%nat)
        by (rewrite delta_decode_length; exact Hblk).
      rewrite (last_eq_nth 32 (delta_decode_mod256 carry (firstn 32 deltas)) carry)
        by lia.
      rewrite (nth_indep (delta_decode_mod256 carry (firstn 32 deltas)) carry 0)
        by lia.
      apply IH.
      exact Hrem. }
  intros blocks32 has_tail16 deltas Hlength.
  apply Hgen.
  exact Hlength.
Qed.

(**
  [delta_encode_simd_wrapper] models [deltaEncodeSIMD]: encodes the scalar tail [skipn
  full_len bytes] using carry [nth (full_len - 1) bytes 0] before running the SIMD
  encoder on [firstn full_len bytes].

  Takes [simd_encode] ([list Z -> list Z]) which is the AVX2 or NEON encoder.
  Takes [full_len] ([nat]) which is [length bytes &^ 15].
  Takes [bytes] ([list Z]) which holds the full column bytes.
*)
Definition delta_encode_simd_wrapper
  (simd_encode : list Z -> list Z) (full_len : nat) (bytes : list Z) : list Z :=
  simd_encode (firstn full_len bytes) ++
  delta_encode_mod256 (nth (full_len - 1) bytes 0) (skipn full_len bytes).

(**
  [delta_decode_simd_wrapper] models [deltaDecodeSIMD]: runs the SIMD decoder on [firstn
  full_len deltas], then decodes the scalar tail [skipn full_len deltas] using carry
  [nth (full_len - 1) prefix 0].

  Takes [simd_decode] ([list Z -> list Z]) which is the AVX2 or NEON decoder.
  Takes [full_len] ([nat]) which is [length deltas &^ 15].
  Takes [deltas] ([list Z]) which holds the full delta-encoded column bytes.
*)
Definition delta_decode_simd_wrapper
  (simd_decode : list Z -> list Z) (full_len : nat) (deltas : list Z) : list Z :=
  let prefix := simd_decode (firstn full_len deltas) in
  prefix ++
  delta_decode_mod256 (nth (full_len - 1) prefix 0) (skipn full_len deltas).

(**
  [delta_encode_wrapper_equiv] proves composing any exact SIMD prefix encoder with the
  Go scalar tail equals [delta_encode_mod256 0 bytes].

  Takes [simd_encode] ([list Z -> list Z]) which matches [delta_encode_mod256 0].
  Takes [full_len] ([nat]) which satisfies [0 < full_len <= length bytes].
  Takes [bytes] ([list Z]) which holds the column bytes.
*)
Theorem delta_encode_wrapper_equiv : forall simd_encode full_len bytes,
  (0 < full_len)%nat ->
  (full_len <= length bytes)%nat ->
  simd_encode (firstn full_len bytes) =
    delta_encode_mod256 0 (firstn full_len bytes) ->
  delta_encode_simd_wrapper simd_encode full_len bytes =
    delta_encode_mod256 0 bytes.
Proof.
  intros simd_encode full_len bytes Hpos Hle Hsimd.
  unfold delta_encode_simd_wrapper.
  rewrite Hsimd.
  replace (delta_encode_mod256 0 bytes)
    with (delta_encode_mod256 0 (firstn full_len bytes ++ skipn full_len bytes))
    by (rewrite firstn_skipn; reflexivity).
  rewrite delta_encode_app.
  f_equal.
  assert (Hflen : length (firstn full_len bytes) = full_len)
    by (rewrite length_firstn; lia).
  rewrite (last_eq_nth full_len (firstn full_len bytes) 0) by lia.
  rewrite nth_firstn.
  replace (Nat.ltb (full_len - 1) full_len) with true
    by (symmetry; apply Nat.ltb_lt; lia).
  reflexivity.
Qed.

(**
  [delta_decode_wrapper_equiv] proves composing any exact SIMD prefix decoder with the
  Go scalar tail equals [delta_decode_mod256 0 deltas].

  Takes [simd_decode] ([list Z -> list Z]) which matches [delta_decode_mod256 0].
  Takes [full_len] ([nat]) which satisfies [0 < full_len <= length deltas].
  Takes [deltas] ([list Z]) which holds the delta bytes.
*)
Theorem delta_decode_wrapper_equiv : forall simd_decode full_len deltas,
  (0 < full_len)%nat ->
  (full_len <= length deltas)%nat ->
  simd_decode (firstn full_len deltas) =
    delta_decode_mod256 0 (firstn full_len deltas) ->
  delta_decode_simd_wrapper simd_decode full_len deltas =
    delta_decode_mod256 0 deltas.
Proof.
  intros simd_decode full_len deltas Hpos Hle Hsimd.
  unfold delta_decode_simd_wrapper.
  rewrite Hsimd.
  replace (delta_decode_mod256 0 deltas)
    with (delta_decode_mod256 0 (firstn full_len deltas ++ skipn full_len deltas))
    by (rewrite firstn_skipn; reflexivity).
  rewrite delta_decode_app.
  f_equal.
  assert (Hflen :
    length (delta_decode_mod256 0 (firstn full_len deltas)) = full_len)
    by (rewrite delta_decode_length, length_firstn; lia).
  rewrite (last_eq_nth full_len
             (delta_decode_mod256 0 (firstn full_len deltas)) 0) by lia.
  reflexivity.
Qed.

(**
  [delta_avx2_roundtrip] proves full AVX2+tail encode followed by AVX2+tail decode is
  the identity on every byte column of length [>= 16].

  Takes [bytes] ([list Z]) which holds bytes in [0, 256) with [length bytes >= 16].
*)
Theorem delta_avx2_roundtrip : forall bytes,
  (16 <= length bytes)%nat ->
  Forall (fun byte_val => 0 <= byte_val < 256) bytes ->
  let full_len := (16 * (length bytes / 16))%nat in
  let blocks32 := (full_len / 32)%nat in
  let has_tail16 := negb (Nat.eqb (full_len mod 32) 0) in
  let encoded :=
    delta_encode_simd_wrapper
      (delta_encode_avx2_loop blocks32 has_tail16 0) full_len bytes in
  delta_decode_simd_wrapper
    (delta_decode_avx2_loop blocks32 has_tail16 0) full_len encoded =
  bytes.
Proof.
  intros bytes Hlength Hbound full_len blocks32 has_tail16 encoded.
  pose proof (Nat.div_mod (length bytes) 16 ltac:(lia)) as Hdm16.
  pose proof (Nat.mod_upper_bound (length bytes) 16 ltac:(lia)) as Hmod16.
  pose proof (Nat.div_mod full_len 32 ltac:(lia)) as Hdm32.
  pose proof (Nat.mod_upper_bound full_len 32 ltac:(lia)) as Hmod32.
  assert (Hfull_pos : (0 < full_len)%nat) by (unfold full_len; lia).
  assert (Hfull_le : (full_len <= length bytes)%nat) by (unfold full_len; lia).
  assert (Hfull_split :
    full_len = (32 * blocks32 + if has_tail16 then 16 else 0)%nat).
  { unfold blocks32, has_tail16.
    assert (Hmod_cases : (full_len mod 32 = 0 \/ full_len mod 32 = 16)%nat).
    { unfold full_len in *.
      pose proof (Nat.div_mod (length bytes / 16) 2 ltac:(lia)) as Hdm2.
      pose proof (Nat.mod_upper_bound (length bytes / 16) 2 ltac:(lia)) as Hmod2.
      lia. }
    destruct (Nat.eqb_spec (full_len mod 32) 0) as [H0 | Hnz];
      cbn [negb]; lia. }
  assert (Henc : encoded = delta_encode_mod256 0 bytes).
  { unfold encoded.
    apply delta_encode_wrapper_equiv; try assumption.
    apply deltaEncodeAVX2_equiv.
    rewrite length_firstn.
    lia. }
  rewrite Henc.
  assert (Henc_len : length (delta_encode_mod256 0 bytes) = length bytes).
  { clear.
    assert (Haux : forall previous items,
      length (delta_encode_mod256 previous items) = length items).
    { intros previous items.
      revert previous.
      induction items as [|head tail IH]; intro previous; cbn; [reflexivity |].
      f_equal.
      apply IH. }
    apply Haux. }
  rewrite delta_decode_wrapper_equiv.
  - apply delta_decode_encode_id.
    exact Hbound.
  - exact Hfull_pos.
  - lia.
  - apply deltaDecodeAVX2_equiv.
    rewrite length_firstn.
    lia.
Qed.

(**
  [delta_neon_roundtrip] proves full NEON+tail encode followed by NEON+tail decode is
  the identity on every byte column of length [>= 16].

  Takes [bytes] ([list Z]) which holds bytes in [0, 256) with [length bytes >= 16].
*)
Theorem delta_neon_roundtrip : forall bytes,
  (16 <= length bytes)%nat ->
  Forall (fun byte_val => 0 <= byte_val < 256) bytes ->
  let blocks16 := (length bytes / 16)%nat in
  let full_len := (16 * blocks16)%nat in
  let encoded :=
    delta_encode_simd_wrapper (delta_encode_neon_loop blocks16 0) full_len bytes in
  delta_decode_simd_wrapper (delta_decode_neon_loop blocks16 0) full_len encoded =
  bytes.
Proof.
  intros bytes Hlength Hbound blocks16 full_len encoded.
  pose proof (Nat.div_mod (length bytes) 16 ltac:(lia)) as Hdm16.
  pose proof (Nat.mod_upper_bound (length bytes) 16 ltac:(lia)) as Hmod16.
  assert (Hfull_pos : (0 < full_len)%nat) by (unfold full_len, blocks16; lia).
  assert (Hfull_le : (full_len <= length bytes)%nat)
    by (unfold full_len, blocks16; lia).
  assert (Henc : encoded = delta_encode_mod256 0 bytes).
  { unfold encoded.
    apply delta_encode_wrapper_equiv; try assumption.
    apply deltaEncodeNEON_equiv.
    rewrite length_firstn.
    lia. }
  rewrite Henc.
  assert (Henc_len : length (delta_encode_mod256 0 bytes) = length bytes).
  { clear.
    assert (Haux : forall previous items,
      length (delta_encode_mod256 previous items) = length items).
    { intros previous items.
      revert previous.
      induction items as [|head tail IH]; intro previous; cbn; [reflexivity |].
      f_equal.
      apply IH. }
    apply Haux. }
  rewrite delta_decode_wrapper_equiv.
  - apply delta_decode_encode_id.
    exact Hbound.
  - exact Hfull_pos.
  - lia.
  - apply deltaDecodeNEON_equiv.
    rewrite length_firstn.
    lia.
Qed.
