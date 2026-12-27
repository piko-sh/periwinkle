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

From Stdlib Require Import ZArith Bool List Lia PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(**
  [u64_bound] is [2^64], the exclusive upper bound on Go [uint64] values.
*)
Definition u64_bound : Z := 18446744073709551616.

(**
  [u32_bound] is [2^32], the exclusive upper bound on Go [uint32] values.
*)
Definition u32_bound : Z := 4294967296.

(**
  [kind_unit] tags a payload-free union variant or absent optional map value.
*)
Definition kind_unit : Z := 1.

(**
  [kind_false] tags boolean [false].
*)
Definition kind_false : Z := 2.

(**
  [kind_true] tags boolean [true].
*)
Definition kind_true : Z := 3.

(**
  [kind_uint] tags a non-negative integer followed by [uvarint(n)].
*)
Definition kind_uint : Z := 4.

(**
  [kind_nint] tags a negative integer followed by [uvarint(-1 - n)].
*)
Definition kind_nint : Z := 5.

(**
  [kind_float] tags a canonical float64 followed by eight big-endian bytes.
*)
Definition kind_float : Z := 6.

(**
  [kind_raw32] tags a raw float32 followed by four big-endian bytes.
*)
Definition kind_raw32 : Z := 7.

(**
  [kind_raw64] tags a raw float64 followed by eight big-endian bytes.
*)
Definition kind_raw64 : Z := 8.

(**
  [kind_string] tags a UTF-8 string preceded by [uvarint(len)].
*)
Definition kind_string : Z := 9.

(**
  [kind_bytes] tags raw bytes preceded by [uvarint(len)].
*)
Definition kind_bytes : Z := 10.

(**
  [kind_list] tags a list of nodes preceded by [uvarint(count)].
*)
Definition kind_list : Z := 11.

(**
  [kind_map] tags a map of sorted keys and nodes preceded by [uvarint(count)].
*)
Definition kind_map : Z := 12.

(**
  [kind_link] tags a 32-byte link digest.
*)
Definition kind_link : Z := 14.

(**
  [kind_record] tags a record of sorted field IDs and nodes.
*)
Definition kind_record : Z := 15.

(**
  [kind_tagged] tags a union variant tag and its payload node.
*)
Definition kind_tagged : Z := 16.

(**
  [kind_time] tags a timestamp (8-byte big-endian Unix nanos plus 4-byte big-endian
  zone offset seconds).
*)
Definition kind_time : Z := 17.

(**
  [root_prefix] is ["PWKD\x01R"], starting every v1 root digest input.
*)
Definition root_prefix : list Z := [80; 87; 75; 68; 1; 82].

(**
  [root_prefix_zero_domain] is ["PWKD\x01R\x00"], for an empty domain.
*)
Definition root_prefix_zero_domain : list Z := [80; 87; 75; 68; 1; 82; 0].

(**
  [link_prefix] is ["PWKD\x01L"], starting every v1 link digest input.
*)
Definition link_prefix : list Z := [80; 87; 75; 68; 1; 76].

(**
  [canonical_nan_bits] is [0x7FF8000000000000], the canonical quiet NaN.
*)
Definition canonical_nan_bits : Z := 9221120237041090560.

(**
  [uvarint_aux] encodes a non-negative integer using at most [S fuel] bytes.

  Takes [fuel] ([nat]) which bounds the number of continuation steps.
  Takes [value] ([Z]) which is the non-negative integer to encode.
*)
Fixpoint uvarint_aux (fuel : nat) (value : Z) : list Z :=
  match fuel with
  | O => [value]
  | S remaining =>
      if value <? 128 then
        [value]
      else
        (Z.modulo value 128 + 128) :: uvarint_aux remaining (value / 128)
  end.

(**
  [uvarint] encodes a 64-bit unsigned integer as minimal unsigned LEB128.

  Takes [value] ([Z]) which is the unsigned integer in [0 <= value < 2^64].
*)
Definition uvarint (value : Z) : list Z :=
  uvarint_aux 9 value.

(**
  [decode_uvarint] parses one unsigned LEB128 integer from the front of [bytes].

  Takes [bytes] ([list Z]) which is the remaining byte stream.
*)
Fixpoint decode_uvarint (bytes : list Z) : option (Z * list Z) :=
  match bytes with
  | [] => None
  | head_byte :: tail_bytes =>
      if head_byte <? 128 then
        Some (head_byte, tail_bytes)
      else
        match decode_uvarint tail_bytes with
        | Some (decoded, suffix) => Some ((head_byte - 128) + decoded * 128, suffix)
        | None => None
        end
  end.

(**
  [uvarint_minimal_bytes] asserts that a byte list is a minimal LEB128 encoding: every
  continuation byte has bit 7 set, the final byte has bit 7 clear, and multi-byte
  encodings never end in a zero byte.
*)
Inductive uvarint_minimal_bytes : list Z -> Prop :=
  (**
    [uv_single] accepts a single terminating byte in [0..127].
  *)
  | uv_single :
      forall b,
        0 <= b < 128 ->
        uvarint_minimal_bytes [b]

  (**
    [uv_cons] prepends a continuation byte in [128..255] to a minimal non-zero tail.
  *)
  | uv_cons :
      forall b rest,
        128 <= b < 256 ->
        uvarint_minimal_bytes rest ->
        rest <> [0] ->
        uvarint_minimal_bytes (b :: rest).

(**
  [uvarint_aux_len] bounds the byte length of [uvarint_aux].
*)
Lemma uvarint_aux_len :
  forall fuel n,
    (1 <= length (uvarint_aux fuel n) <= S fuel)%nat.
Proof.
  induction fuel as [| f IH]; intros n; cbn.
  - lia.
  - destruct (n <? 128); cbn; [lia |].
    specialize (IH (n / 128)).
    lia.
Qed.

(**
  [uvarint_len_bound] proves every [uint64] encodes to 1..10 bytes.
*)
Theorem uvarint_len_bound :
  forall n,
    (1 <= length (uvarint n) <= 10)%nat.
Proof.
  intros n.
  exact (uvarint_aux_len 9 n).
Qed.

(**
  [uvarint_aux_pos_neq_zero] shows [uvarint_aux] of a positive value is never the single
  zero byte [[0]].
*)
Lemma uvarint_aux_pos_neq_zero :
  forall fuel n,
    0 < n ->
    uvarint_aux fuel n <> [0].
Proof.
  intros [| f] n Hpos; cbn.
  - intro Heq.
    injection Heq as H0.
    lia.
  - destruct (n <? 128) eqn:Hlt.
    + intro Heq.
      injection Heq as H0.
      lia.
    + intro Heq.
      injection Heq as H0 _.
      pose proof (Z.mod_pos_bound n 128 ltac:(lia)).
      lia.
Qed.

(**
  [uvarint_aux_minimal] proves [uvarint_aux] produces minimal LEB128 bytes whenever [0
  <= n < 128 ^ (Z.of_nat (S fuel))].
*)
Lemma uvarint_aux_minimal :
  forall fuel n,
    0 <= n < 128 ^ Z.of_nat (S fuel) ->
    uvarint_minimal_bytes (uvarint_aux fuel n).
Proof.
  induction fuel as [| f IH]; intros n Hn; cbn in *.
  - constructor.
    lia.
  - destruct (n <? 128) eqn:Hlt.
    + apply Z.ltb_lt in Hlt.
      constructor.
      lia.
    + apply Z.ltb_ge in Hlt.
      assert (Hpow : 128 ^ Z.of_nat (S (S f)) = 128 * 128 ^ Z.of_nat (S f)).
      { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
        reflexivity. }
      assert (Hdiv : 0 <= n / 128 < 128 ^ Z.of_nat (S f)).
      { split; [apply Z.div_pos; lia |].
        apply Z.div_lt_upper_bound; lia. }
      assert (Hdiv_pos : 0 < n / 128).
      { pose proof (Z.div_mod n 128 ltac:(lia)).
        pose proof (Z.mod_pos_bound n 128 ltac:(lia)).
        lia. }
      pose proof (Z.mod_pos_bound n 128 ltac:(lia)).
      constructor.
      * lia.
      * apply IH.
        exact Hdiv.
      * apply uvarint_aux_pos_neq_zero.
        exact Hdiv_pos.
Qed.

(**
  [uvarint_minimal] proves every [uint64] encoding is minimal LEB128.
*)
Theorem uvarint_minimal :
  forall n,
    0 <= n < u64_bound ->
    uvarint_minimal_bytes (uvarint n).
Proof.
  intros n Hn.
  apply uvarint_aux_minimal.
  unfold u64_bound in Hn.
  cbn in *.
  lia.
Qed.

(**
  [decode_uvarint_aux_roundtrip] proves [decode_uvarint] recovers [n] and leaves any
  trailing suffix [rest] untouched.
*)
Lemma decode_uvarint_aux_roundtrip :
  forall fuel n rest,
    0 <= n < 128 ^ Z.of_nat (S fuel) ->
    decode_uvarint (uvarint_aux fuel n ++ rest) = Some (n, rest).
Proof.
  induction fuel as [| f IH]; intros n rest Hn; cbn in *.
  - destruct (n <? 128) eqn:Hlt.
    + reflexivity.
    + apply Z.ltb_ge in Hlt.
      lia.
  - destruct (n <? 128) eqn:Hlt.
    + cbn [decode_uvarint app].
      rewrite Hlt.
      reflexivity.
    + apply Z.ltb_ge in Hlt.
      cbn [decode_uvarint app].
      pose proof (Z.mod_pos_bound n 128 ltac:(lia)) as Hmod.
      destruct (n mod 128 + 128 <? 128) eqn:Hcont.
      * apply Z.ltb_lt in Hcont.
        lia.
      * assert (Hpow : 128 ^ Z.of_nat (S (S f)) = 128 * 128 ^ Z.of_nat (S f)).
        { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
          reflexivity. }
        assert (Hdiv : 0 <= n / 128 < 128 ^ Z.of_nat (S f)).
        { split; [apply Z.div_pos; lia |].
          apply Z.div_lt_upper_bound; lia. }
        rewrite (IH (n / 128) rest Hdiv).
        f_equal.
        f_equal.
        pose proof (Z.div_mod n 128 ltac:(lia)).
        lia.
Qed.

(**
  [decode_uvarint_roundtrip] proves exact round-trip decoding of [uvarint].
*)
Theorem decode_uvarint_roundtrip :
  forall n rest,
    0 <= n < u64_bound ->
    decode_uvarint (uvarint n ++ rest) = Some (n, rest).
Proof.
  intros n rest Hn.
  apply decode_uvarint_aux_roundtrip.
  unfold u64_bound in Hn.
  cbn in *.
  lia.
Qed.

(**
  [uvarint_prefix_free] proves [uvarint] is prefix-free and injective on [uint64].
*)
Theorem uvarint_prefix_free :
  forall a b r1 r2,
    0 <= a < u64_bound ->
    0 <= b < u64_bound ->
    uvarint a ++ r1 = uvarint b ++ r2 ->
    a = b /\ r1 = r2.
Proof.
  intros a b r1 r2 Ha Hb Heq.
  pose proof (decode_uvarint_roundtrip a r1 Ha) as Hda.
  pose proof (decode_uvarint_roundtrip b r2 Hb) as Hdb.
  rewrite Heq in Hda.
  rewrite Hda in Hdb.
  injection Hdb as -> ->.
  split; reflexivity.
Qed.

(**
  [uvarint_minimal_decode_pos] proves that any minimal LEB128 encoding other than [[0]]
  decodes to a strictly positive integer.
*)
Lemma uvarint_minimal_decode_pos :
  forall bs v rest,
    uvarint_minimal_bytes bs ->
    bs <> [0] ->
    decode_uvarint (bs ++ rest) = Some (v, rest) ->
    0 < v.
Proof.
  intros bs v rest Hmin.
  revert v.
  induction Hmin as [b Hb | b bs' Hb Hrest IH Hne]; intros v Hnz Hdec.
  - cbn in Hdec.
    assert (Hlt : (b <? 128) = true) by (apply Z.ltb_lt; lia).
    rewrite Hlt in Hdec.
    injection Hdec as <-.
    assert (Hb_nz : b <> 0) by (intro; subst; apply Hnz; reflexivity).
    lia.
  - cbn in Hdec.
    assert (Hge : (b <? 128) = false) by (apply Z.ltb_ge; lia).
    rewrite Hge in Hdec.
    destruct (decode_uvarint (bs' ++ rest)) as [[v' tail] |] eqn:Hdec';
      [| discriminate Hdec].
    injection Hdec as H1 H2.
    subst.
    specialize (IH v' Hne eq_refl).
    assert (Hcheck : 0 < b - 128 + v' * 128) by lia.
    exact Hcheck.
Qed.

(**
  [uvarint_minimal_reencode] proves that re-encoding any minimal LEB128 byte list of
  length at most [S fuel] reproduces the exact original bytes.
*)
Lemma uvarint_minimal_reencode :
  forall bs fuel v rest,
    uvarint_minimal_bytes bs ->
    (length bs <= S fuel)%nat ->
    decode_uvarint (bs ++ rest) = Some (v, rest) ->
    uvarint_aux fuel v = bs.
Proof.
  intros bs.
  induction bs as [| b bs' IH]; intros fuel v rest Hmin Hlength Hdec.
  - inversion Hmin.
  - inversion Hmin as [b0 Hb0 Heq | b0 r0 Hb0 Hr0 Hne Heq]; subst.
    + cbn in Hdec.
      assert (Hlt : (b <? 128) = true) by (apply Z.ltb_lt; lia).
      rewrite Hlt in Hdec.
      injection Hdec as <-.
      destruct fuel as [| f]; cbn; [reflexivity | rewrite Hlt; reflexivity].
    + destruct fuel as [| f].
      * inversion Hr0; subst;
          cbn in Hlength;
          lia.
      * cbn [decode_uvarint app] in Hdec.
        assert (Hge : (b <? 128) = false) by (apply Z.ltb_ge; lia).
        rewrite Hge in Hdec.
        destruct (decode_uvarint (bs' ++ rest)) as [[v' tail] |] eqn:Hdec';
          [| discriminate Hdec].
        injection Hdec as Hv Htail.
        rewrite Htail in Hdec'.
        rewrite <- Hv.
        clear Hv Htail.
        pose proof (uvarint_minimal_decode_pos bs' v' rest Hr0 Hne Hdec') as Hv'_pos.
        cbn [uvarint_aux].
        assert (Hv_ge : (b - 128 + v' * 128 <? 128) = false) by (apply Z.ltb_ge; lia).
        rewrite Hv_ge.
        assert (Hmod : (b - 128 + v' * 128) mod 128 = b - 128).
        { rewrite Z.mod_add by lia.
          apply Z.mod_small.
          lia. }
        assert (Hdiv : (b - 128 + v' * 128) / 128 = v').
        { rewrite Z.div_add by lia.
          rewrite Z.div_small by lia.
          lia. }
        rewrite Hmod, Hdiv.
        f_equal; [lia |].
        apply (IH f v' rest Hr0 ltac:(cbn in Hlength; lia) Hdec').
Qed.

(**
  [encode_u32_be] encodes a 32-bit unsigned integer as four big-endian bytes.

  Takes [value] ([Z]) which is the 32-bit unsigned integer.
*)
Definition encode_u32_be (value : Z) : list Z :=
  [Z.modulo (value / 16777216) 256;
   Z.modulo (value / 65536) 256;
   Z.modulo (value / 256) 256;
   Z.modulo value 256].

(**
  [decode_u32_be] reconstructs a 32-bit unsigned integer from four big-endian bytes.

  Takes [byte0] ([Z]) which is the most significant byte.
  Takes [byte1] ([Z]) which is the second byte.
  Takes [byte2] ([Z]) which is the third byte.
  Takes [byte3] ([Z]) which is the least significant byte.
*)
Definition decode_u32_be (byte0 byte1 byte2 byte3 : Z) : Z :=
  byte3 + 256 * (byte2 + 256 * (byte1 + 256 * byte0)).

(**
  [decode_encode_u32_be] proves round-trip invertibility of [encode_u32_be].
*)
Lemma decode_encode_u32_be :
  forall n,
    0 <= n < u32_bound ->
    decode_u32_be
      (Z.modulo (n / 16777216) 256)
      (Z.modulo (n / 65536) 256)
      (Z.modulo (n / 256) 256)
      (Z.modulo n 256) = n.
Proof.
  intros n Hn.
  unfold decode_u32_be, u32_bound in *.
  assert (H0 : n = 256 * (n / 256) + n mod 256) by (apply Z.div_mod; lia).
  assert (H1 : n / 256 = 256 * ((n / 256) / 256) + (n / 256) mod 256)
    by (apply Z.div_mod; lia).
  assert (H2 : n / 65536 = 256 * ((n / 65536) / 256) + (n / 65536) mod 256)
    by (apply Z.div_mod; lia).
  rewrite Z.div_div in H1 by lia.
  change (256 * 256) with 65536 in H1.
  rewrite Z.div_div in H2 by lia.
  change (65536 * 256) with 16777216 in H2.
  assert (H3 : (n / 16777216) mod 256 = n / 16777216).
  { apply Z.mod_small.
    split; [apply Z.div_pos; lia |].
    apply Z.div_lt_upper_bound; lia. }
  lia.
Qed.

(**
  [encode_u32_be_prefix_free] proves [encode_u32_be] is prefix-free and injective on [0
  <= n < 2^32].
*)
Theorem encode_u32_be_prefix_free :
  forall a b r1 r2,
    0 <= a < u32_bound ->
    0 <= b < u32_bound ->
    encode_u32_be a ++ r1 = encode_u32_be b ++ r2 ->
    a = b /\ r1 = r2.
Proof.
  intros a b r1 r2 Ha Hb Heq.
  unfold encode_u32_be in Heq.
  cbn in Heq.
  injection Heq as H0 H1 H2 H3 Hr.
  split; [| exact Hr].
  rewrite <- (decode_encode_u32_be a Ha).
  rewrite <- (decode_encode_u32_be b Hb).
  rewrite H0, H1, H2, H3.
  reflexivity.
Qed.

(**
  [encode_u64_be] encodes a 64-bit unsigned integer as eight big-endian bytes.

  Takes [value] ([Z]) which is the 64-bit unsigned integer.
*)
Definition encode_u64_be (value : Z) : list Z :=
  encode_u32_be (value / u32_bound) ++ encode_u32_be (Z.modulo value u32_bound).

(**
  [encode_u64_be_prefix_free] proves [encode_u64_be] is prefix-free and injective on [0
  <= n < 2^64].
*)
Theorem encode_u64_be_prefix_free :
  forall a b r1 r2,
    0 <= a < u64_bound ->
    0 <= b < u64_bound ->
    encode_u64_be a ++ r1 = encode_u64_be b ++ r2 ->
    a = b /\ r1 = r2.
Proof.
  intros a b r1 r2 Ha Hb Heq.
  unfold encode_u64_be in Heq.
  rewrite <- !app_assoc in Heq.
  assert (Hha : 0 <= a / u32_bound < u32_bound).
  { unfold u64_bound, u32_bound in *.
    split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (Hhb : 0 <= b / u32_bound < u32_bound).
  { unfold u64_bound, u32_bound in *.
    split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (Hla : 0 <= a mod u32_bound < u32_bound)
    by (apply Z.mod_pos_bound; unfold u32_bound; lia).
  assert (Hlb : 0 <= b mod u32_bound < u32_bound)
    by (apply Z.mod_pos_bound; unfold u32_bound; lia).
  apply encode_u32_be_prefix_free in Heq; [| exact Hha | exact Hhb].
  destruct Heq as [Hhi Hrest].
  apply encode_u32_be_prefix_free in Hrest; [| exact Hla | exact Hlb].
  destruct Hrest as [Hlo Hr].
  split; [| exact Hr].
  pose proof (Z.div_mod a u32_bound ltac:(unfold u32_bound; lia)).
  pose proof (Z.div_mod b u32_bound ltac:(unfold u32_bound; lia)).
  lia.
Qed.

(**
  [encode_int] encodes any signed integer: non-negative values use [kind_uint] and
  [uvarint value]; negative values use [kind_nint] and [uvarint (-1 - value)].

  Takes [value] ([Z]) which is the signed integer to encode.
*)
Definition encode_int (value : Z) : list Z :=
  if value <? 0 then
    kind_nint :: uvarint (-1 - value)
  else
    kind_uint :: uvarint value.

(**
  [encode_int_nonneg_eq_uint] shows non-negative signed integers encode identically to
  unsigned integers.
*)
Theorem encode_int_nonneg_eq_uint :
  forall v,
    0 <= v ->
    encode_int v = kind_uint :: uvarint v.
Proof.
  intros v Hv.
  unfold encode_int.
  destruct (v <? 0) eqn:Hlt; [apply Z.ltb_lt in Hlt; lia | reflexivity].
Qed.

(**
  [encode_int_prefix_free] proves [encode_int] is prefix-free and injective over all
  [-2^64 <= v < 2^64].
*)
Theorem encode_int_prefix_free :
  forall a b r1 r2,
    -u64_bound <= a < u64_bound ->
    -u64_bound <= b < u64_bound ->
    encode_int a ++ r1 = encode_int b ++ r2 ->
    a = b /\ r1 = r2.
Proof.
  intros a b r1 r2 Ha Hb Heq.
  unfold encode_int in Heq.
  destruct (a <? 0) eqn:Ea; destruct (b <? 0) eqn:Eb; cbn [app] in Heq.
  - apply Z.ltb_lt in Ea, Eb.
    assert (Htail : uvarint (-1 - a) ++ r1 = uvarint (-1 - b) ++ r2)
      by exact (f_equal (@tl Z) Heq).
    apply uvarint_prefix_free in Htail; try lia.
    destruct Htail as [Hm Hr].
    split; [lia | exact Hr].
  - unfold kind_nint, kind_uint in Heq.
    discriminate Heq.
  - unfold kind_nint, kind_uint in Heq.
    discriminate Heq.
  - apply Z.ltb_ge in Ea, Eb.
    assert (Htail : uvarint a ++ r1 = uvarint b ++ r2)
      by exact (f_equal (@tl Z) Heq).
    apply uvarint_prefix_free in Htail; try lia.
    exact Htail.
Qed.

(**
  [Node] represents an abstract PWKD1 logical value across all 15 wire kinds ([NBool]
  covers both [kind_false] and [kind_true]).
*)
Inductive Node : Type :=
  (**
    [NUnit] represents the PWKD1 unit value.
  *)
  | NUnit   : Node

  (**
    [NBool] represents a Boolean value, encoded as [kind_false] or [kind_true].
  *)
  | NBool   : bool -> Node

  (**
    [NUint] represents an unsigned 64-bit integer value.
  *)
  | NUint   : Z -> Node

  (**
    [NNint] represents a negative integer value encoded by its magnitude.
  *)
  | NNint   : Z -> Node

  (**
    [NFloat] represents a canonicalised IEEE 754 binary64 bit pattern.
  *)
  | NFloat  : Z -> Node

  (**
    [NRaw32] represents an opaque 32-bit word.
  *)
  | NRaw32  : Z -> Node

  (**
    [NRaw64] represents an opaque 64-bit word.
  *)
  | NRaw64  : Z -> Node

  (**
    [NString] represents a UTF-8 byte sequence.
  *)
  | NString : list Z -> Node

  (**
    [NBytes] represents an arbitrary raw byte slice.
  *)
  | NBytes  : list Z -> Node

  (**
    [NList] represents an ordered sequence of child nodes.
  *)
  | NList   : list Node -> Node

  (**
    [NMap] represents a key-sorted list of byte-key and value-node pairs.
  *)
  | NMap    : list (list Z * Node) -> Node

  (**
    [NLink] represents a content-addressed 32-byte digest link to another record.
  *)
  | NLink   : list Z -> Node

  (**
    [NRecord] represents a field-ID-sorted list of record fields.
  *)
  | NRecord : list (Z * Node) -> Node

  (**
    [NTagged] represents a union variant tag paired with its payload node.
  *)
  | NTagged : Z -> Node -> Node

  (**
    [NTime] represents a timestamp as unsigned 64-bit nanos bit pattern and unsigned
    32-bit zone offset bit pattern.
  *)
  | NTime   : Z -> Z -> Node.

(**
  [node_wf] enforces the PWKD1 range and length bounds on a [Node].

  Takes [node] ([Node]) which is the logical node to validate.
*)
Fixpoint node_wf (node : Node) : Prop :=
  match node with
  | NUnit => True
  | NBool _ => True
  | NUint v => 0 <= v < u64_bound
  | NNint m => 0 <= m < u64_bound
  | NFloat bits => 0 <= bits < u64_bound
  | NRaw32 bits => 0 <= bits < u32_bound
  | NRaw64 bits => 0 <= bits < u64_bound
  | NString bs => Z.of_nat (length bs) < u64_bound
  | NBytes bs => Z.of_nat (length bs) < u64_bound
  | NList items =>
      Z.of_nat (length items) < u64_bound /\
      (fix all_wf (xs : list Node) : Prop :=
         match xs with
         | [] => True
         | x :: rest => node_wf x /\ all_wf rest
         end) items
  | NMap entries =>
      Z.of_nat (length entries) < u64_bound /\
      (fix all_map_wf (es : list (list Z * Node)) : Prop :=
         match es with
         | [] => True
         | (k, v) :: rest =>
             Z.of_nat (length k) < u64_bound /\ node_wf v /\ all_map_wf rest
         end) entries
  | NLink digest => length digest = 32%nat
  | NRecord fields =>
      Z.of_nat (length fields) < u64_bound /\
      (fix all_rec_wf (fs : list (Z * Node)) : Prop :=
         match fs with
         | [] => True
         | (fid, v) :: rest =>
             0 <= fid < u64_bound /\ node_wf v /\ all_rec_wf rest
         end) fields
  | NTagged tag payload =>
      0 <= tag < u64_bound /\ node_wf payload
  | NTime nanos offset =>
      0 <= nanos < u64_bound /\ 0 <= offset < u32_bound
  end.

(**
  [encode_node] serialises a PWKD1 [Node] into its canonical byte sequence.

  Takes [node] ([Node]) which is the logical node to encode.
*)
Fixpoint encode_node (node : Node) : list Z :=
  match node with
  | NUnit => [kind_unit]
  | NBool false => [kind_false]
  | NBool true => [kind_true]
  | NUint v => kind_uint :: uvarint v
  | NNint m => kind_nint :: uvarint m
  | NFloat bits => kind_float :: encode_u64_be bits
  | NRaw32 bits => kind_raw32 :: encode_u32_be bits
  | NRaw64 bits => kind_raw64 :: encode_u64_be bits
  | NString bs => kind_string :: uvarint (Z.of_nat (length bs)) ++ bs
  | NBytes bs => kind_bytes :: uvarint (Z.of_nat (length bs)) ++ bs
  | NList items =>
      kind_list ::
      uvarint (Z.of_nat (length items)) ++
      (fix enc_list (xs : list Node) : list Z :=
         match xs with
         | [] => []
         | x :: rest => encode_node x ++ enc_list rest
         end) items
  | NMap entries =>
      kind_map ::
      uvarint (Z.of_nat (length entries)) ++
      (fix enc_map (es : list (list Z * Node)) : list Z :=
         match es with
         | [] => []
         | (k, v) :: rest =>
             uvarint (Z.of_nat (length k)) ++ k ++ encode_node v ++ enc_map rest
         end) entries
  | NLink digest => kind_link :: digest
  | NRecord fields =>
      kind_record ::
      uvarint (Z.of_nat (length fields)) ++
      (fix enc_rec (fs : list (Z * Node)) : list Z :=
         match fs with
         | [] => []
         | (fid, v) :: rest =>
             uvarint fid ++ encode_node v ++ enc_rec rest
         end) fields
  | NTagged tag payload =>
      kind_tagged :: uvarint tag ++ encode_node payload
  | NTime nanos offset =>
      kind_time :: encode_u64_be nanos ++ encode_u32_be offset
  end.

(**
  [app_eq_of_len] splits an equality of list concatenations with equal-length left
  halves.
*)
Lemma app_eq_of_len :
  forall (A : Type) (l1 l2 r1 r2 : list A),
    length l1 = length l2 ->
    l1 ++ r1 = l2 ++ r2 ->
    l1 = l2 /\ r1 = r2.
Proof.
  intros A l1.
  induction l1 as [| x xs IH]; intros [| y ys] r1 r2 Hlength Heq; cbn in *.
  - split; [reflexivity | exact Heq].
  - discriminate Hlength.
  - discriminate Hlength.
  - injection Heq as <- Htail.
    destruct (IH ys r1 r2 ltac:(lia) Htail) as [-> ->].
    split; reflexivity.
Qed.

(**
  [Node_ind_nested] provides a strong structural induction principle for [Node] that
  descends through [NList], [NMap], and [NRecord].
*)
Lemma Node_ind_nested :
  forall P : Node -> Prop,
    P NUnit ->
    (forall b, P (NBool b)) ->
    (forall v, P (NUint v)) ->
    (forall m, P (NNint m)) ->
    (forall bits, P (NFloat bits)) ->
    (forall bits, P (NRaw32 bits)) ->
    (forall bits, P (NRaw64 bits)) ->
    (forall bs, P (NString bs)) ->
    (forall bs, P (NBytes bs)) ->
    (forall items, Forall P items -> P (NList items)) ->
    (forall entries, Forall (fun kv => P (snd kv)) entries -> P (NMap entries)) ->
    (forall digest, P (NLink digest)) ->
    (forall fields, Forall (fun fv => P (snd fv)) fields -> P (NRecord fields)) ->
    (forall tag payload, P payload -> P (NTagged tag payload)) ->
    (forall nanos offset, P (NTime nanos offset)) ->
    forall n, P n.
Proof.
  intros P Hunit Hbool Huint Hnint Hflt Hraw32 Hraw64 Hstr Hbytes
    Hlist Hmap Hlink Hrec Htag Htime.
  fix IH 1.
  intros [| b | v | m | bits | bits | bits | bs | bs
          | items | entries | digest | fields | tag payload | nanos offset].
  - exact Hunit.
  - exact (Hbool b).
  - exact (Huint v).
  - exact (Hnint m).
  - exact (Hflt bits).
  - exact (Hraw32 bits).
  - exact (Hraw64 bits).
  - exact (Hstr bs).
  - exact (Hbytes bs).
  - apply Hlist.
    induction items as [| x xs IHxs]; constructor; [apply IH | exact IHxs].
  - apply Hmap.
    induction entries as [| [k v] es IHes]; constructor; [apply IH | exact IHes].
  - exact (Hlink digest).
  - apply Hrec.
    induction fields as [| [fid v] fs IHfs]; constructor; [apply IH | exact IHfs].
  - apply Htag.
    apply IH.
  - exact (Htime nanos offset).
Qed.

(**
  [encode_node_prefix_free] proves that PWKD1 node encodings are prefix-free and
  injective across all 15 node kinds.

  The proof has one case for each constructor of [Node], in declaration order.

  Takes [n1] ([Node]) which is the first well-formed node.
  Takes [n2] ([Node]) which is the second well-formed node.
  Takes [r1] ([list Z]) which is any trailing byte stream after [n1].
  Takes [r2] ([list Z]) which is any trailing byte stream after [n2].
*)
Theorem encode_node_prefix_free :
  forall n1 n2 r1 r2,
    node_wf n1 ->
    node_wf n2 ->
    encode_node n1 ++ r1 = encode_node n2 ++ r2 ->
    n1 = n2 /\ r1 = r2.
Proof.
  intros n1.
  induction n1 as
    [ | b1 | v1 | m1 | bits1 | bits1 | bits1 | bs1 | bs1
    | items1 IHitems | entries1 IHentries | d1 | fields1 IHfields | tag1 p1 IHp | nanos1 off1]
    using Node_ind_nested;
    intros n2 r1 r2 Hwf1 Hwf2 Heq;
    destruct n2 as
      [ | b2 | v2 | m2 | bits2 | bits2 | bits2 | bs2 | bs2
      | items2 | entries2 | d2 | fields2 | tag2 p2 | nanos2 off2];
    try (destruct b1; cbn [encode_node app] in Heq;
         try destruct b2; cbn [encode_node app] in Heq;
         unfold kind_unit, kind_false, kind_true, kind_uint, kind_nint,
                kind_float, kind_raw32, kind_raw64, kind_string, kind_bytes,
                kind_list, kind_map, kind_link, kind_record, kind_tagged, kind_time in Heq;
         discriminate Heq);
    try (destruct b2; cbn [encode_node app] in Heq;
         unfold kind_unit, kind_false, kind_true, kind_uint, kind_nint,
                kind_float, kind_raw32, kind_raw64, kind_string, kind_bytes,
                kind_list, kind_map, kind_link, kind_record, kind_tagged, kind_time in Heq;
         discriminate Heq);
    try (cbn [encode_node app] in Heq;
         unfold kind_unit, kind_false, kind_true, kind_uint, kind_nint,
                kind_float, kind_raw32, kind_raw64, kind_string, kind_bytes,
                kind_list, kind_map, kind_link, kind_record, kind_tagged, kind_time in Heq;
         discriminate Heq).
  - cbn [encode_node app] in Heq.
    injection Heq as ->.
    split; reflexivity.
  - destruct b1, b2; cbn [encode_node app] in Heq;
      unfold kind_false, kind_true in Heq; try discriminate Heq;
      injection Heq as ->; split; reflexivity.
  - cbn [encode_node app] in Heq.
    assert (Htail : uvarint v1 ++ r1 = uvarint v2 ++ r2)
      by exact (f_equal (@tl Z) Heq).
    apply uvarint_prefix_free in Htail; [| exact Hwf1 | exact Hwf2].
    destruct Htail as [-> ->].
    split; reflexivity.
  - cbn [encode_node app] in Heq.
    assert (Htail : uvarint m1 ++ r1 = uvarint m2 ++ r2)
      by exact (f_equal (@tl Z) Heq).
    apply uvarint_prefix_free in Htail; [| exact Hwf1 | exact Hwf2].
    destruct Htail as [-> ->].
    split; reflexivity.
  - cbn [encode_node app] in Heq.
    assert (Htail : encode_u64_be bits1 ++ r1 = encode_u64_be bits2 ++ r2)
      by exact (f_equal (@tl Z) Heq).
    apply encode_u64_be_prefix_free in Htail; [| exact Hwf1 | exact Hwf2].
    destruct Htail as [-> ->].
    split; reflexivity.
  - cbn [encode_node app] in Heq.
    assert (Htail : encode_u32_be bits1 ++ r1 = encode_u32_be bits2 ++ r2)
      by exact (f_equal (@tl Z) Heq).
    apply encode_u32_be_prefix_free in Htail; [| exact Hwf1 | exact Hwf2].
    destruct Htail as [-> ->].
    split; reflexivity.
  - cbn [encode_node app] in Heq.
    assert (Htail : encode_u64_be bits1 ++ r1 = encode_u64_be bits2 ++ r2)
      by exact (f_equal (@tl Z) Heq).
    apply encode_u64_be_prefix_free in Htail; [| exact Hwf1 | exact Hwf2].
    destruct Htail as [-> ->].
    split; reflexivity.
  - cbn [encode_node app] in Heq.
    assert (Htail : (uvarint (Z.of_nat (length bs1)) ++ bs1) ++ r1 =
                    (uvarint (Z.of_nat (length bs2)) ++ bs2) ++ r2)
      by exact (f_equal (@tl Z) Heq).
    rewrite <- !app_assoc in Htail.
    apply uvarint_prefix_free in Htail; try (cbn in Hwf1, Hwf2; lia).
    destruct Htail as [Hlength Hrest].
    apply app_eq_of_len in Hrest; [| lia].
    destruct Hrest as [-> ->].
    split; reflexivity.
  - cbn [encode_node app] in Heq.
    assert (Htail : (uvarint (Z.of_nat (length bs1)) ++ bs1) ++ r1 =
                    (uvarint (Z.of_nat (length bs2)) ++ bs2) ++ r2)
      by exact (f_equal (@tl Z) Heq).
    rewrite <- !app_assoc in Htail.
    apply uvarint_prefix_free in Htail; try (cbn in Hwf1, Hwf2; lia).
    destruct Htail as [Hlength Hrest].
    apply app_eq_of_len in Hrest; [| lia].
    destruct Hrest as [-> ->].
    split; reflexivity.
  - cbn [node_wf] in Hwf1, Hwf2.
    destruct Hwf1 as [Hlen1 Hall1].
    destruct Hwf2 as [Hlen2 Hall2].
    cbn [encode_node app] in Heq.
    apply (f_equal (@tl Z)) in Heq.
    cbn [tl] in Heq.
    rewrite <- !app_assoc in Heq.
    apply uvarint_prefix_free in Heq; try lia.
    destruct Heq as [Hlength Hrest].
    assert (Hitems : items1 = items2 /\ r1 = r2).
    { clear Hlen1 Hlen2.
      assert (Hnat : length items1 = length items2) by lia.
      clear Hlength.
      revert items2 r1 r2 Hall1 Hall2 Hnat Hrest.
      induction IHitems as [| x1 xs1 IHx IHxs IHrest];
        intros [| x2 xs2] r1' r2' Ha1 Ha2 Hnat Hrest'; cbn in *.
      - split; [reflexivity | exact Hrest'].
      - discriminate Hnat.
      - discriminate Hnat.
      - destruct Ha1 as [Hx1 Hxs1].
        destruct Ha2 as [Hx2 Hxs2].
        rewrite <- !app_assoc in Hrest'.
        apply IHx in Hrest'; [| exact Hx1 | exact Hx2].
        destruct Hrest' as [<- Htail'].
        apply (IHrest xs2 r1' r2' Hxs1 Hxs2 ltac:(lia)) in Htail'.
        destruct Htail' as [<- <-].
        split; reflexivity. }
    destruct Hitems as [-> ->].
    split; reflexivity.
  - cbn [node_wf] in Hwf1, Hwf2.
    destruct Hwf1 as [Hlen1 Hall1].
    destruct Hwf2 as [Hlen2 Hall2].
    cbn [encode_node app] in Heq.
    apply (f_equal (@tl Z)) in Heq.
    cbn [tl] in Heq.
    rewrite <- !app_assoc in Heq.
    apply uvarint_prefix_free in Heq; try lia.
    destruct Heq as [Hlength Hrest].
    assert (Hentries : entries1 = entries2 /\ r1 = r2).
    { clear Hlen1 Hlen2.
      assert (Hnat : length entries1 = length entries2) by lia.
      clear Hlength.
      revert entries2 r1 r2 Hall1 Hall2 Hnat Hrest.
      induction IHentries as [| [k1 v1] es1 IHv IHes IHrest];
        intros [| [k2 v2] es2] r1' r2' Ha1 Ha2 Hnat Hrest'; cbn in *.
      - split; [reflexivity | exact Hrest'].
      - discriminate Hnat.
      - discriminate Hnat.
      - destruct Ha1 as [Hk1 [Hv1 Hes1]].
        destruct Ha2 as [Hk2 [Hv2 Hes2]].
        rewrite <- !app_assoc in Hrest'.
        apply uvarint_prefix_free in Hrest'; try lia.
        destruct Hrest' as [Hklen Hafter_klen].
        apply app_eq_of_len in Hafter_klen; [| lia].
        destruct Hafter_klen as [<- Hafter_k].
        apply IHv in Hafter_k; [| exact Hv1 | exact Hv2].
        destruct Hafter_k as [<- Hafter_v].
        apply (IHrest es2 r1' r2' Hes1 Hes2 ltac:(lia)) in Hafter_v.
        destruct Hafter_v as [<- <-].
        split; reflexivity. }
    destruct Hentries as [-> ->].
    split; reflexivity.
  - cbn [node_wf] in Hwf1, Hwf2.
    cbn [encode_node app] in Heq.
    assert (Htail : d1 ++ r1 = d2 ++ r2) by exact (f_equal (@tl Z) Heq).
    apply app_eq_of_len in Htail; [| lia].
    destruct Htail as [-> ->].
    split; reflexivity.
  - cbn [node_wf] in Hwf1, Hwf2.
    destruct Hwf1 as [Hlen1 Hall1].
    destruct Hwf2 as [Hlen2 Hall2].
    cbn [encode_node app] in Heq.
    apply (f_equal (@tl Z)) in Heq.
    cbn [tl] in Heq.
    rewrite <- !app_assoc in Heq.
    apply uvarint_prefix_free in Heq; try lia.
    destruct Heq as [Hlength Hrest].
    assert (Hfields : fields1 = fields2 /\ r1 = r2).
    { clear Hlen1 Hlen2.
      assert (Hnat : length fields1 = length fields2) by lia.
      clear Hlength.
      revert fields2 r1 r2 Hall1 Hall2 Hnat Hrest.
      induction IHfields as [| [f1 v1] fs1 IHv IHfs IHrest];
        intros [| [f2 v2] fs2] r1' r2' Ha1 Ha2 Hnat Hrest'; cbn in *.
      - split; [reflexivity | exact Hrest'].
      - discriminate Hnat.
      - discriminate Hnat.
      - destruct Ha1 as [Hf1 [Hv1 Hfs1]].
        destruct Ha2 as [Hf2 [Hv2 Hfs2]].
        rewrite <- !app_assoc in Hrest'.
        apply uvarint_prefix_free in Hrest'; [| exact Hf1 | exact Hf2].
        destruct Hrest' as [<- Hafter_f].
        apply IHv in Hafter_f; [| exact Hv1 | exact Hv2].
        destruct Hafter_f as [<- Hafter_v].
        apply (IHrest fs2 r1' r2' Hfs1 Hfs2 ltac:(lia)) in Hafter_v.
        destruct Hafter_v as [<- <-].
        split; reflexivity. }
    destruct Hfields as [-> ->].
    split; reflexivity.
  - cbn [node_wf] in Hwf1, Hwf2.
    destruct Hwf1 as [Ht1 Hp1].
    destruct Hwf2 as [Ht2 Hp2].
    cbn [encode_node app] in Heq.
    apply (f_equal (@tl Z)) in Heq.
    cbn [tl] in Heq.
    rewrite <- !app_assoc in Heq.
    apply uvarint_prefix_free in Heq; [| exact Ht1 | exact Ht2].
    destruct Heq as [<- Hafter_t].
    apply IHp in Hafter_t; [| exact Hp1 | exact Hp2].
    destruct Hafter_t as [<- <-].
    split; reflexivity.
  - cbn [node_wf] in Hwf1, Hwf2.
    destruct Hwf1 as [Hn1 Ho1].
    destruct Hwf2 as [Hn2 Ho2].
    cbn [encode_node app] in Heq.
    apply (f_equal (@tl Z)) in Heq.
    cbn [tl] in Heq.
    rewrite <- !app_assoc in Heq.
    apply encode_u64_be_prefix_free in Heq; [| exact Hn1 | exact Hn2].
    destruct Heq as [<- Hafter_n].
    apply encode_u32_be_prefix_free in Hafter_n; [| exact Ho1 | exact Ho2].
    destruct Hafter_n as [<- <-].
    split; reflexivity.
Qed.

(**
  [root_input] builds the exact SHA-256 input for a root digest with domain [domain] and
  encoded root node [payload].

  Takes [domain] ([list Z]) which holds the application separation domain bytes.
  Takes [payload] ([list Z]) which holds the encoded root node bytes.
*)
Definition root_input (domain payload : list Z) : list Z :=
  root_prefix ++ uvarint (Z.of_nat (length domain)) ++ domain ++ payload.

(**
  [link_input] builds the exact SHA-256 input for a link digest of an encoded linked
  record [payload].

  Takes [payload] ([list Z]) which holds the encoded linked record bytes.
*)
Definition link_input (payload : list Z) : list Z :=
  link_prefix ++ payload.

(**
  [root_link_domain_disjoint] proves no root digest input can ever equal any link digest
  input.
*)
Theorem root_link_domain_disjoint :
  forall domain root_payload link_payload,
    root_input domain root_payload <> link_input link_payload.
Proof.
  intros domain root_payload link_payload Heq.
  unfold root_input, link_input, root_prefix, link_prefix in Heq.
  cbn in Heq.
  injection Heq as H5.
  lia.
Qed.

(**
  [root_input_injective] proves that the domain-separated root framing is injective in
  both the domain and the encoded node payload.
*)
Theorem root_input_injective :
  forall d1 d2 p1 p2,
    Z.of_nat (length d1) < u64_bound ->
    Z.of_nat (length d2) < u64_bound ->
    root_input d1 p1 = root_input d2 p2 ->
    d1 = d2 /\ p1 = p2.
Proof.
  intros d1 d2 p1 p2 Hd1 Hd2 Heq.
  unfold root_input, root_prefix in Heq.
  cbn [app] in Heq.
  assert (Htail :
    uvarint (Z.of_nat (length d1)) ++ d1 ++ p1 =
    uvarint (Z.of_nat (length d2)) ++ d2 ++ p2).
  { do 6 apply (f_equal (@tl Z)) in Heq.
    exact Heq. }
  apply uvarint_prefix_free in Htail; try lia.
  destruct Htail as [Hlength Hrest].
  apply app_eq_of_len in Hrest; [| lia].
  exact Hrest.
Qed.

(**
  [root_zero_domain_shortcut] proves that [Digester.Begin(nil)]'s pre-baked
  ["PWKD\x01R\x00"] prefix equals [root_input []].
*)
Theorem root_zero_domain_shortcut :
  forall payload,
    root_input [] payload = root_prefix_zero_domain ++ payload.
Proof.
  intros payload.
  reflexivity.
Qed.

(**
  [digest_buf_size] is the 512-byte SHA-256 batching buffer width.
*)
Definition digest_buf_size : nat := 512%nat.

(**
  [BufState] models the active SHA-256 stream split across flushed bytes [buf_hashed]
  and pending bytes [buf_pending].
*)
Record BufState : Type := mkBufState {
  (**
    [buf_hashed] holds the bytes already flushed into the SHA-256 hasher.
  *)
  buf_hashed  : list Z;

  (**
    [buf_pending] holds the bytes queued in the batching buffer awaiting flush.
  *)
  buf_pending : list Z
}.

(**
  [buf_stream] is the total logical byte stream represented by [state].

  Takes [state] ([BufState]) which holds flushed and buffered bytes.
*)
Definition buf_stream (state : BufState) : list Z :=
  buf_hashed state ++ buf_pending state.

(**
  [buf_wf] states that pending bytes never exceed [digest_buf_size].

  Takes [state] ([BufState]) which holds flushed and buffered bytes.
*)
Definition buf_wf (state : BufState) : Prop :=
  (length (buf_pending state) <= digest_buf_size)%nat.

(**
  [buf_flush] flushes all pending bytes into [buf_hashed].

  Takes [state] ([BufState]) which holds flushed and buffered bytes.
*)
Definition buf_flush (state : BufState) : BufState :=
  mkBufState (buf_hashed state ++ buf_pending state) [].

(**
  [buf_write_byte] mirrors [Digester.byte1]: flush when full, then append.

  Takes [state] ([BufState]) which holds flushed and buffered bytes.
  Takes [byte_value] ([Z]) which is the byte to append.
*)
Definition buf_write_byte (state : BufState) (byte_value : Z) : BufState :=
  let next_state :=
    if Nat.leb digest_buf_size (length (buf_pending state)) then
      buf_flush state
    else
      state
  in
  mkBufState (buf_hashed next_state) (buf_pending next_state ++ [byte_value]).

(**
  [buf_write_bytes] writes a sequence of bytes through [buf_write_byte].

  Takes [state] ([BufState]) which holds flushed and buffered bytes.
  Takes [bytes] ([list Z]) which holds the bytes to append.
*)
Fixpoint buf_write_bytes (state : BufState) (bytes : list Z) : BufState :=
  match bytes with
  | [] => state
  | head_byte :: tail_bytes =>
      buf_write_bytes (buf_write_byte state head_byte) tail_bytes
  end.

(**
  [buf_flush_preserves_stream] proves flushing never changes the logical hashed byte
  stream.
*)
Theorem buf_flush_preserves_stream :
  forall st, buf_stream (buf_flush st) = buf_stream st.
Proof.
  intros [hashed pending].
  unfold buf_stream, buf_flush.
  cbn.
  apply app_nil_r.
Qed.

(**
  [buf_write_byte_stream] proves [buf_write_byte] appends exactly [[b]] to the logical
  stream and preserves [buf_wf].
*)
Theorem buf_write_byte_stream :
  forall st b,
    buf_wf st ->
    buf_stream (buf_write_byte st b) = buf_stream st ++ [b] /\
    buf_wf (buf_write_byte st b).
Proof.
  intros [hashed pending] b Hwell_formed.
  unfold buf_wf, buf_write_byte, buf_flush, buf_stream in *.
  cbn [buf_hashed buf_pending] in *.
  destruct (Nat.leb digest_buf_size (length pending)) eqn:Hfull.
  - cbn [buf_hashed buf_pending app].
    split; [reflexivity | unfold digest_buf_size; cbn; lia].
  - apply Nat.leb_gt in Hfull.
    cbn [buf_hashed buf_pending].
    rewrite app_assoc.
    split; [reflexivity | rewrite length_app; cbn; lia].
Qed.

(**
  [buf_write_bytes_stream] proves arbitrary writes across any number of 512-byte flushes
  produce the exact concatenated byte stream.
*)
Theorem buf_write_bytes_stream :
  forall bs st,
    buf_wf st ->
    buf_stream (buf_write_bytes st bs) = buf_stream st ++ bs /\
    buf_wf (buf_write_bytes st bs).
Proof.
  induction bs as [| b rest IH]; intros st Hwell_formed; cbn.
  - rewrite app_nil_r.
    split; [reflexivity | exact Hwell_formed].
  - destruct (buf_write_byte_stream st b Hwell_formed) as [Hst1 Hwf1].
    destruct (IH (buf_write_byte st b) Hwf1) as [Hst2 Hwf2].
    rewrite Hst2, Hst1, <- app_assoc.
    split; [reflexivity | exact Hwf2].
Qed.

(**
  [LinkStatus] mirrors [linkInProgress] and [linkDone] in [wire/digest].
*)
Inductive LinkStatus : Type :=
  (**
    [LSInProgress] marks a linked record currently active on the traversal stack.
  *)
  | LSInProgress : LinkStatus

  (**
    [LSDone] stores the finalised digest bytes of a completed linked record.
  *)
  | LSDone       : list Z -> LinkStatus.

(**
  [LinkError] names link-stack failures reported by [Digester].
*)
Inductive LinkError : Type :=
  (**
    [LECycle] reports a cycle encountered while traversing linked records.
  *)
  | LECycle      : LinkError

  (**
    [LEUnbalanced] reports a mismatched link start or end call on the stack.
  *)
  | LEUnbalanced : LinkError.

(**
  [LinkMachine] tracks the memo table, active link stack, and first error.
*)
Record LinkMachine : Type := mkLinkMachine {
  (**
    [lm_memo] maps each seen record key to its current [LinkStatus].
  *)
  lm_memo  : list (Z * LinkStatus);

  (**
    [lm_stack] holds the active keys currently open from top to bottom.
  *)
  lm_stack : list Z;

  (**
    [lm_err] records the first [LinkError] raised, if any.
  *)
  lm_err   : option LinkError
}.

(**
  [lm_lookup] looks up a link key in the memo table.

  Takes [key] ([Z]) which identifies the linked record.
  Takes [memo] ([list (Z * LinkStatus)]) which maps visited keys to states.
*)
Fixpoint lm_lookup (key : Z) (memo : list (Z * LinkStatus)) : option LinkStatus :=
  match memo with
  | [] => None
  | (entry_key, status) :: rest =>
      if Z.eqb entry_key key then Some status else lm_lookup key rest
  end.

(**
  [lm_set] updates or inserts a key's link status in the memo table.

  Takes [key] ([Z]) which identifies the linked record.
  Takes [status] ([LinkStatus]) which records the link state.
  Takes [memo] ([list (Z * LinkStatus)]) which holds prior entries.
*)
Definition lm_set
  (key : Z) (status : LinkStatus) (memo : list (Z * LinkStatus)) :
  list (Z * LinkStatus) :=
  (key, status) :: memo.

(**
  [lm_fail] records the first error, preserving any earlier error.

  Takes [machine] ([LinkMachine]) which holds the current link-stack state.
  Takes [err] ([LinkError]) which describes the failure to record.
*)
Definition lm_fail (machine : LinkMachine) (err : LinkError) : LinkMachine :=
  match lm_err machine with
  | Some _ => machine
  | None => mkLinkMachine (lm_memo machine) (lm_stack machine) (Some err)
  end.

(**
  [lm_reuse] mirrors [Digester.ReuseLink]: returns [(reused, next_state)].

  Takes [machine] ([LinkMachine]) which holds the current link-stack state.
  Takes [key] ([Z]) which identifies the linked record to look up.
*)
Definition lm_reuse (machine : LinkMachine) (key : Z) : bool * LinkMachine :=
  match lm_lookup key (lm_memo machine) with
  | None => (false, machine)
  | Some LSInProgress => (true, lm_fail machine LECycle)
  | Some (LSDone _) => (true, machine)
  end.

(**
  [lm_begin] mirrors [Digester.BeginLink].

  Takes [machine] ([LinkMachine]) which holds the current link-stack state.
  Takes [key] ([Z]) which identifies the linked record being entered.
*)
Definition lm_begin (machine : LinkMachine) (key : Z) : LinkMachine :=
  mkLinkMachine
    (lm_set key LSInProgress (lm_memo machine))
    (key :: lm_stack machine)
    (lm_err machine).

(**
  [lm_end] mirrors [Digester.EndLink].

  Takes [machine] ([LinkMachine]) which holds the current link-stack state.
  Takes [digest] ([list Z]) which holds the finished 32-byte link digest.
*)
Definition lm_end (machine : LinkMachine) (digest : list Z) : LinkMachine :=
  match lm_stack machine with
  | [] => lm_fail machine LEUnbalanced
  | top :: rest =>
      mkLinkMachine
        (lm_set top (LSDone digest) (lm_memo machine))
        rest
        (lm_err machine)
  end.

(**
  [lm_sum_check] mirrors the stack balance check in [Digester.Sum].

  Takes [machine] ([LinkMachine]) which holds the link-stack state at [Sum].
*)
Definition lm_sum_check (machine : LinkMachine) : LinkMachine :=
  match lm_stack machine with
  | [] => machine
  | _ :: _ => lm_fail machine LEUnbalanced
  end.

(**
  [lm_inv] states that while no error has occurred, [lm_stack] has no duplicates and its
  members are precisely the [LSInProgress] entries.

  Takes [machine] ([LinkMachine]) which holds the current link-stack state.
*)
Definition lm_inv (machine : LinkMachine) : Prop :=
  NoDup (lm_stack machine) /\
  forall key,
    In key (lm_stack machine) <-> lm_lookup key (lm_memo machine) = Some LSInProgress.

(**
  [lm_lookup_set_same] looks up a freshly updated key.
*)
Lemma lm_lookup_set_same :
  forall k st memo,
    lm_lookup k (lm_set k st memo) = Some st.
Proof.
  intros k st memo.
  cbn.
  rewrite Z.eqb_refl.
  reflexivity.
Qed.

(**
  [lm_lookup_set_other] looks up a key different from the updated key.
*)
Lemma lm_lookup_set_other :
  forall k1 k2 st memo,
    k1 <> k2 ->
    lm_lookup k1 (lm_set k2 st memo) = lm_lookup k1 memo.
Proof.
  intros k1 k2 st memo Hne.
  cbn.
  destruct (k2 =? k1) eqn:Heq; [apply Z.eqb_eq in Heq; lia | reflexivity].
Qed.

(**
  [lm_reuse_cycle_on_active] proves reusing any key currently on the link stack always
  reports [LECycle] when no earlier error exists.
*)
Theorem lm_reuse_cycle_on_active :
  forall m key,
    lm_inv m ->
    lm_err m = None ->
    In key (lm_stack m) ->
    fst (lm_reuse m key) = true /\ lm_err (snd (lm_reuse m key)) = Some LECycle.
Proof.
  intros m key [_ Hiff] Herr Hin.
  unfold lm_reuse.
  rewrite (proj1 (Hiff key) Hin).
  unfold lm_fail.
  rewrite Herr.
  cbn.
  split; reflexivity.
Qed.

(**
  [lm_begin_preserves_inv] proves [lm_begin] on an absent key preserves [lm_inv] and
  pushes [key] onto the stack.
*)
Theorem lm_begin_preserves_inv :
  forall m key,
    lm_inv m ->
    lm_lookup key (lm_memo m) = None ->
    lm_inv (lm_begin m key).
Proof.
  intros m key [Hnd Hiff] Hnone.
  unfold lm_inv, lm_begin.
  cbn [lm_memo lm_stack lm_err].
  split.
  - constructor; [| exact Hnd].
    intro Hin.
    apply (proj1 (Hiff key)) in Hin.
    congruence.
  - intro k.
    destruct (Z.eq_dec k key) as [-> | Hne].
    + rewrite lm_lookup_set_same.
      split.
      * intros _.
        reflexivity.
      * intros _.
        left.
        reflexivity.
    + rewrite (lm_lookup_set_other k key LSInProgress (lm_memo m) Hne).
      rewrite <- Hiff.
      split.
      * intros [Heq | Hin]; [congruence | exact Hin].
      * intros Hin.
        right.
        exact Hin.
Qed.

(**
  [lm_end_preserves_inv] proves [lm_end] on a non-empty stack pops the top key, marks it
  [LSDone], and preserves [lm_inv].
*)
Theorem lm_end_preserves_inv :
  forall m top rest digest,
    lm_inv m ->
    lm_stack m = top :: rest ->
    lm_inv (lm_end m digest) /\
    lm_stack (lm_end m digest) = rest /\
    lm_lookup top (lm_memo (lm_end m digest)) = Some (LSDone digest).
Proof.
  intros m top rest digest [Hnd Hiff] Hst.
  unfold lm_inv, lm_end.
  rewrite Hst in *.
  inversion Hnd as [| ? ? Hnot_in Hnd_rest]; subst.
  split; [split | split].
  - exact Hnd_rest.
  - intro k.
    cbn [lm_memo lm_stack lm_err].
    destruct (Z.eq_dec k top) as [-> | Hne].
    + rewrite lm_lookup_set_same.
      split; [intro Hin; contradiction | discriminate].
    + rewrite (lm_lookup_set_other k top (LSDone digest) (lm_memo m) Hne).
      rewrite <- Hiff.
      split.
      * intros Hin.
        right.
        exact Hin.
      * intros [Heq | Hin]; [congruence | exact Hin].
  - reflexivity.
  - cbn [lm_memo lm_stack lm_err].
    apply lm_lookup_set_same.
Qed.

(**
  [lm_end_empty_unbalanced] proves an unmatched [EndLink] sets [LEUnbalanced].
*)
Theorem lm_end_empty_unbalanced :
  forall m digest,
    lm_err m = None ->
    lm_stack m = [] ->
    lm_err (lm_end m digest) = Some LEUnbalanced.
Proof.
  intros m digest Herr Hst.
  unfold lm_end, lm_fail.
  rewrite Hst, Herr.
  reflexivity.
Qed.

(**
  [lm_sum_nonempty_unbalanced] proves calling [Sum] with an active link on the stack
  sets [LEUnbalanced].
*)
Theorem lm_sum_nonempty_unbalanced :
  forall m top rest,
    lm_err m = None ->
    lm_stack m = top :: rest ->
    lm_err (lm_sum_check m) = Some LEUnbalanced.
Proof.
  intros m top rest Herr Hst.
  unfold lm_sum_check, lm_fail.
  rewrite Hst, Herr.
  reflexivity.
Qed.

(**
  [ascii_high_bit_mask] is [0x8080808080808080], selecting bit 7 of every byte in a
  64-bit word.
*)
Definition ascii_high_bit_mask : Z := 9259542123273814144.

(**
  [pack_u64_le] packs eight byte values into a 64-bit little-endian word.

  Takes [byte0] ([Z]) through [byte7] ([Z]) which are the eight bytes from least
  significant to most significant.
*)
Definition pack_u64_le (byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7 : Z) : Z :=
  byte0 + 256 * (byte1 + 256 * (byte2 + 256 * (byte3 +
  256 * (byte4 + 256 * (byte5 + 256 * (byte6 + 256 * byte7)))))).

(**
  [byte_bit7_false_iff] relates bit 7 of a byte to the ASCII bound [< 128].

  Takes [byte_value] ([Z]) which lies in [0 <= byte_value < 256].
*)
Lemma byte_bit7_false_iff :
  forall byte_value,
    0 <= byte_value < 256 ->
    Z.testbit byte_value 7 = false <-> byte_value < 128.
Proof.
  intros byte_value Hbound.
  rewrite Z.testbit_eqb by lia.
  change (2 ^ 7) with 128.
  pose proof (Z.div_mod byte_value 128 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound byte_value 128 ltac:(lia)) as Hmod.
  assert (Hdiv : byte_value / 128 = 0 \/ byte_value / 128 = 1) by lia.
  destruct Hdiv as [Hdiv0 | Hdiv1].
  - rewrite Hdiv0.
    cbn.
    split; [intros _; lia | intros _; reflexivity].
  - rewrite Hdiv1.
    cbn.
    split; [discriminate | lia].
Qed.

(**
  [pack_u64_le_bit] extracts bit [8 * lane + 7] of a packed 64-bit word.

  Takes [byte0] ([Z]) through [byte7] ([Z]) which are the eight byte values.
*)
Lemma pack_u64_le_bit :
  forall byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7,
    0 <= byte0 < 256 -> 0 <= byte1 < 256 ->
    0 <= byte2 < 256 -> 0 <= byte3 < 256 ->
    0 <= byte4 < 256 -> 0 <= byte5 < 256 ->
    0 <= byte6 < 256 -> 0 <= byte7 < 256 ->
    Z.testbit (pack_u64_le byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7) 7 =
      Z.testbit byte0 7 /\
    Z.testbit (pack_u64_le byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7) 15 =
      Z.testbit byte1 7 /\
    Z.testbit (pack_u64_le byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7) 23 =
      Z.testbit byte2 7 /\
    Z.testbit (pack_u64_le byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7) 31 =
      Z.testbit byte3 7 /\
    Z.testbit (pack_u64_le byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7) 39 =
      Z.testbit byte4 7 /\
    Z.testbit (pack_u64_le byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7) 47 =
      Z.testbit byte5 7 /\
    Z.testbit (pack_u64_le byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7) 55 =
      Z.testbit byte6 7 /\
    Z.testbit (pack_u64_le byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7) 63 =
      Z.testbit byte7 7.
Proof.
  intros b0 b1 b2 b3 b4 b5 b6 b7 H0 H1 H2 H3 H4 H5 H6 H7.
  unfold pack_u64_le.
  assert (Hstep : forall low high bit,
    0 <= low < 256 ->
    0 <= high ->
    8 <= bit ->
    Z.testbit (low + 256 * high) bit = Z.testbit high (bit - 8)).
  { intros low high bit Hlow Hhigh Hbit.
    rewrite Z.testbit_eqb, Z.testbit_eqb by lia.
    replace (2 ^ bit) with (256 * 2 ^ (bit - 8)).
    - rewrite <- Z.div_div by (first [ lia | apply Z.pow_pos_nonneg; lia ]).
      rewrite (Z.mul_comm 256 high), Z.div_add by lia.
      rewrite (Z.div_small low 256) by lia.
      rewrite Z.add_0_l.
      reflexivity.
    - change 256 with (2 ^ 8).
      rewrite <- Z.pow_add_r by lia.
      f_equal.
      lia. }
  assert (Hlow7 : forall low high,
    0 <= low < 256 ->
    0 <= high ->
    Z.testbit (low + 256 * high) 7 = Z.testbit low 7).
  { intros low high Hlow Hhigh.
    rewrite !Z.testbit_eqb by lia.
    change (2 ^ 7) with 128.
    replace (256 * high) with ((2 * high) * 128) by lia.
    rewrite Z.div_add by lia.
    replace (2 * high) with (high * 2) by lia.
    rewrite Z.mod_add by lia.
    reflexivity. }
  repeat split.
  - apply Hlow7; lia.
  - rewrite Hstep by lia.
    apply Hlow7; lia.
  - do 2 rewrite Hstep by lia.
    apply Hlow7; lia.
  - do 3 rewrite Hstep by lia.
    apply Hlow7; lia.
  - do 4 rewrite Hstep by lia.
    apply Hlow7; lia.
  - do 5 rewrite Hstep by lia.
    apply Hlow7; lia.
  - do 6 rewrite Hstep by lia.
    apply Hlow7; lia.
  - do 7 rewrite Hstep by lia.
    reflexivity.
Qed.

(**
  [ascii_high_bit_mask_spec] classifies every bit position below 64 of
  [ascii_high_bit_mask]: only the eight byte-top positions [7, 15, ..., 63] are set.

  Takes [bit] ([Z]) which lies in [0 <= bit < 64].
*)
Local Lemma ascii_high_bit_mask_spec :
  forall bit,
    0 <= bit < 64 ->
    bit = 7 \/ bit = 15 \/ bit = 23 \/ bit = 31 \/
    bit = 39 \/ bit = 47 \/ bit = 55 \/ bit = 63 \/
    Z.testbit ascii_high_bit_mask bit = false.
Proof.
  intros bit Hbit.
  assert (Hcheck :
    forallb
      (fun index =>
         let pos := Z.of_nat index in
         (Z.eqb pos 7 || Z.eqb pos 15 || Z.eqb pos 23 || Z.eqb pos 31 ||
          Z.eqb pos 39 || Z.eqb pos 47 || Z.eqb pos 55 || Z.eqb pos 63 ||
          negb (Z.testbit ascii_high_bit_mask pos))%bool)
      (seq 0 64) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hcheck.
  specialize (Hcheck (Z.to_nat bit) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in Hcheck by lia.
  repeat rewrite Bool.orb_true_iff in Hcheck.
  rewrite Bool.negb_true_iff in Hcheck.
  destruct Hcheck as [[[[[[[[H7 | H15] | H23] | H31] | H39] | H47] | H55] | H63] | Hfalse].
  - left. apply Z.eqb_eq. exact H7.
  - right; left. apply Z.eqb_eq. exact H15.
  - do 2 right; left. apply Z.eqb_eq. exact H23.
  - do 3 right; left. apply Z.eqb_eq. exact H31.
  - do 4 right; left. apply Z.eqb_eq. exact H39.
  - do 5 right; left. apply Z.eqb_eq. exact H47.
  - do 6 right; left. apply Z.eqb_eq. exact H55.
  - do 7 right; left. apply Z.eqb_eq. exact H63.
  - do 8 right. exact Hfalse.
Qed.

(**
  [swar_ascii_word_iff] proves that testing [word & 0x8080808080808080 = 0] is exact for
  all eight bytes of [word] being ASCII ([< 128]).

  Takes [byte0] ([Z]) through [byte7] ([Z]) which are the eight byte values.
*)
Theorem swar_ascii_word_iff :
  forall byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7,
    0 <= byte0 < 256 -> 0 <= byte1 < 256 ->
    0 <= byte2 < 256 -> 0 <= byte3 < 256 ->
    0 <= byte4 < 256 -> 0 <= byte5 < 256 ->
    0 <= byte6 < 256 -> 0 <= byte7 < 256 ->
    Z.land (pack_u64_le byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7)
      ascii_high_bit_mask = 0 <->
    byte0 < 128 /\ byte1 < 128 /\ byte2 < 128 /\ byte3 < 128 /\
    byte4 < 128 /\ byte5 < 128 /\ byte6 < 128 /\ byte7 < 128.
Proof.
  intros b0 b1 b2 b3 b4 b5 b6 b7 H0 H1 H2 H3 H4 H5 H6 H7.
  pose proof (pack_u64_le_bit b0 b1 b2 b3 b4 b5 b6 b7 H0 H1 H2 H3 H4 H5 H6 H7)
    as (Hb0 & Hb1 & Hb2 & Hb3 & Hb4 & Hb5 & Hb6 & Hb7).
  set (word := pack_u64_le b0 b1 b2 b3 b4 b5 b6 b7) in *.
  split.
  - intros Hzero.
    assert (Hbit : forall bit,
      0 <= bit ->
      Z.testbit ascii_high_bit_mask bit = true ->
      Z.testbit word bit = false).
    { intros bit Hnn Hmask.
      assert (Heq : Z.testbit (Z.land word ascii_high_bit_mask) bit = false).
      { rewrite Hzero.
        apply Z.bits_0. }
      rewrite Z.land_spec, Hmask, Bool.andb_true_r in Heq.
      exact Heq. }
    repeat split;
      apply byte_bit7_false_iff; try lia.
    + rewrite <- Hb0.
      apply Hbit; [lia | vm_compute; reflexivity].
    + rewrite <- Hb1.
      apply Hbit; [lia | vm_compute; reflexivity].
    + rewrite <- Hb2.
      apply Hbit; [lia | vm_compute; reflexivity].
    + rewrite <- Hb3.
      apply Hbit; [lia | vm_compute; reflexivity].
    + rewrite <- Hb4.
      apply Hbit; [lia | vm_compute; reflexivity].
    + rewrite <- Hb5.
      apply Hbit; [lia | vm_compute; reflexivity].
    + rewrite <- Hb6.
      apply Hbit; [lia | vm_compute; reflexivity].
    + rewrite <- Hb7.
      apply Hbit; [lia | vm_compute; reflexivity].
  - intros (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
    apply Z.bits_inj'.
    intros bit Hnn.
    rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_dec bit 64) as [Hlt64 | Hge64].
    + pose proof (ascii_high_bit_mask_spec bit (conj Hnn Hlt64)) as Hcases.
      destruct Hcases as
        [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | Hmask_false]]]]]]]].
      * rewrite Hb0, (proj2 (byte_bit7_false_iff b0 H0) A0).
        reflexivity.
      * rewrite Hb1, (proj2 (byte_bit7_false_iff b1 H1) A1).
        reflexivity.
      * rewrite Hb2, (proj2 (byte_bit7_false_iff b2 H2) A2).
        reflexivity.
      * rewrite Hb3, (proj2 (byte_bit7_false_iff b3 H3) A3).
        reflexivity.
      * rewrite Hb4, (proj2 (byte_bit7_false_iff b4 H4) A4).
        reflexivity.
      * rewrite Hb5, (proj2 (byte_bit7_false_iff b5 H5) A5).
        reflexivity.
      * rewrite Hb6, (proj2 (byte_bit7_false_iff b6 H6) A6).
        reflexivity.
      * rewrite Hb7, (proj2 (byte_bit7_false_iff b7 H7) A7).
        reflexivity.
      * rewrite Hmask_false, Bool.andb_false_r.
        reflexivity.
    + assert (Hhigh : Z.testbit ascii_high_bit_mask bit = false).
      { apply Z.bits_above_log2; [unfold ascii_high_bit_mask; lia |].
        assert (Hlog : Z.log2 ascii_high_bit_mask = 63) by (vm_compute; reflexivity).
        lia. }
      rewrite Hhigh, Bool.andb_false_r.
      reflexivity.
Qed.

(**
  [swar_four_words_ascii_iff] lifts [swar_ascii_word_iff] to the four-word OR check [(w0
  | w1 | w2 | w3) & 0x8080808080808080 = 0] used in [isAllASCII] and [validUTF8Bytes].

  Takes [word0] ([Z]) through [word3] ([Z]) which are four non-negative words.
*)
Theorem swar_four_words_ascii_iff :
  forall word0 word1 word2 word3,
    0 <= word0 -> 0 <= word1 -> 0 <= word2 -> 0 <= word3 ->
    Z.land (Z.lor (Z.lor (Z.lor word0 word1) word2) word3) ascii_high_bit_mask = 0 <->
    Z.land word0 ascii_high_bit_mask = 0 /\
    Z.land word1 ascii_high_bit_mask = 0 /\
    Z.land word2 ascii_high_bit_mask = 0 /\
    Z.land word3 ascii_high_bit_mask = 0.
Proof.
  intros word0 word1 word2 word3 Hw0 Hw1 Hw2 Hw3.
  rewrite !Z.land_lor_distr_l.
  split.
  - intros Hzero.
    assert (Hnn0 : 0 <= Z.land word0 ascii_high_bit_mask)
      by (apply Z.land_nonneg; left; exact Hw0).
    assert (Hnn1 : 0 <= Z.land word1 ascii_high_bit_mask)
      by (apply Z.land_nonneg; left; exact Hw1).
    assert (Hnn2 : 0 <= Z.land word2 ascii_high_bit_mask)
      by (apply Z.land_nonneg; left; exact Hw2).
    assert (Hnn3 : 0 <= Z.land word3 ascii_high_bit_mask)
      by (apply Z.land_nonneg; left; exact Hw3).
    apply Z.lor_eq_0_iff in Hzero as [H012 H3].
    apply Z.lor_eq_0_iff in H012 as [H01 H2].
    apply Z.lor_eq_0_iff in H01 as [H0 H1].
    repeat split; assumption.
  - intros (H0 & H1 & H2 & H3).
    rewrite H0, H1, H2, H3.
    reflexivity.
Qed.
