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

From Stdlib Require Import ZArith Lia List Bool String.
Import ListNotations.
Local Open Scope Z_scope.

(**
  [utf8Byte1High_digest] pins the SHA-256 digest of [utf8Byte1High<>] in
  [wire/asm_utf8_amd64.s].
*)
Definition utf8Byte1High_digest : string :=
  "sha256:29a1b506196de15ca9ae03b6298f602ffd7fb7036b17b481cc653527bd7fb29d"%string.

(**
  [utf8Byte1High_bytes] holds the exact 16 bytes of [utf8Byte1High<>].
*)
Definition utf8Byte1High_bytes : list Z :=
  [2; 2; 2; 2; 2; 2; 2; 2; 128; 128; 128; 128; 33; 1; 21; 73]%Z.

(**
  [utf8Byte1Low_digest] pins the SHA-256 digest of [utf8Byte1Low<>] in
  [wire/asm_utf8_amd64.s].
*)
Definition utf8Byte1Low_digest : string :=
  "sha256:11da33928a65e7cb22b85e01ae3388889e81a50a9155572b72beef6b96574d76"%string.

(**
  [utf8Byte1Low_bytes] holds the exact 16 bytes of [utf8Byte1Low<>].
*)
Definition utf8Byte1Low_bytes : list Z :=
  [231; 163; 131; 131; 139; 203; 203; 203;
   203; 203; 203; 203; 203; 219; 203; 203]%Z.

(**
  [utf8Byte2High_digest] pins the SHA-256 digest of [utf8Byte2High<>] in
  [wire/asm_utf8_amd64.s].
*)
Definition utf8Byte2High_digest : string :=
  "sha256:a83c2cbf3bd12ffe685c4ba518ba33260bb80d3b70621563804baf276fa7e367"%string.

(**
  [utf8Byte2High_bytes] holds the exact 16 bytes of [utf8Byte2High<>].
*)
Definition utf8Byte2High_bytes : list Z :=
  [1; 1; 1; 1; 1; 1; 1; 1; 230; 174; 186; 186; 1; 1; 1; 1]%Z.

(**
  [utf8Incomplete32_digest] pins the SHA-256 digest of [utf8Incomplete32<>] in
  [wire/asm_utf8_amd64.s].
*)
Definition utf8Incomplete32_digest : string :=
  "sha256:229b22cb159dc7f471fa857ba746ecbf061528c45132373b3ca768906fc00bb6"%string.

(**
  [utf8Incomplete32_bytes] holds the exact 32 bytes of [utf8Incomplete32<>].
*)
Definition utf8Incomplete32_bytes : list Z :=
  [255; 255; 255; 255; 255; 255; 255; 255;
   255; 255; 255; 255; 255; 255; 255; 255;
   255; 255; 255; 255; 255; 255; 255; 255;
   255; 255; 255; 255; 255; 239; 223; 191]%Z.

(**
  [utf8TablesNEON_digest] pins the SHA-256 digest of [utf8TablesNEON<>] in
  [wire/asm_utf8_arm64.s].
*)
Definition utf8TablesNEON_digest : string :=
  "sha256:c9d77e1d403d273efd32c5463916f2fc447e9d6b36a5aa21203edd7e719a9251"%string.

(**
  [utf8TablesNEON_bytes] holds the exact 64 bytes of [utf8TablesNEON<>].
*)
Definition utf8TablesNEON_bytes : list Z :=
  [2; 2; 2; 2; 2; 2; 2; 2; 128; 128; 128; 128; 33; 1; 21; 73;
   231; 163; 131; 131; 139; 203; 203; 203;
   203; 203; 203; 203; 203; 219; 203; 203;
   1; 1; 1; 1; 1; 1; 1; 1; 230; 174; 186; 186; 1; 1; 1; 1;
   255; 255; 255; 255; 255; 255; 255; 255;
   255; 255; 255; 255; 255; 239; 223; 191]%Z.

(**
  [neon_tables_match_avx2] proves [utf8TablesNEON<>] packs the exact same three 16-byte
  lookup tables and 16-byte incomplete thresholds as AVX2.
*)
Theorem neon_tables_match_avx2 :
  utf8TablesNEON_bytes =
  utf8Byte1High_bytes ++
  utf8Byte1Low_bytes ++
  utf8Byte2High_bytes ++
  skipn 16 utf8Incomplete32_bytes.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [lut_lookup] indexes a 16-byte RODATA table by a 4-bit nibble.

  Takes [table] ([list Z]) which holds the 16 table entries.
  Takes [nibble] ([Z]) which is the index in [0..15].
*)
Definition lut_lookup (table : list Z) (nibble : Z) : Z :=
  nth (Z.to_nat nibble) table 0.

(**
  [kl_err2_nibs] computes the two-byte error mask from three 4-bit nibbles.

  Takes [prev_high] ([Z]) which is the high nibble of the previous byte.
  Takes [prev_low] ([Z]) which is the low nibble of the previous byte.
  Takes [curr_high] ([Z]) which is the high nibble of the current byte.
*)
Definition kl_err2_nibs (prev_high prev_low curr_high : Z) : Z :=
  Z.land
    (Z.land (lut_lookup utf8Byte1High_bytes prev_high)
            (lut_lookup utf8Byte1Low_bytes prev_low))
    (lut_lookup utf8Byte2High_bytes curr_high).

(**
  [kl_err2_byte] computes the two-byte error mask for adjacent bytes.

  Takes [prev_byte] ([Z]) which is the preceding byte.
  Takes [curr_byte] ([Z]) which is the current byte.
*)
Definition kl_err2_byte (prev_byte curr_byte : Z) : Z :=
  kl_err2_nibs (prev_byte / 16) (prev_byte mod 16) (curr_byte / 16).

(**
  [sub_usat8] models unsigned saturating 8-bit subtraction [VPSUBUSB].

  Takes [left] ([Z]) which is the minuend byte.
  Takes [right] ([Z]) which is the subtrahend byte.
*)
Definition sub_usat8 (left right : Z) : Z :=
  if Z.ltb left right then 0 else left - right.

(**
  [kl_is34_avx2] models the AVX2 3/4-byte continuation expectation bit: [VPSUBUSB 0xDF],
  [VPSUBUSB 0xEF], [VPOR], signed [VPCMPGTB 0], masked by [0x80].

  Takes [prev3] ([Z]) which is the byte three positions earlier.
  Takes [prev2] ([Z]) which is the byte two positions earlier.
*)
Definition kl_is34_avx2 (prev3 prev2 : Z) : Z :=
  let sub2 := sub_usat8 prev2 223 in
  let sub3 := sub_usat8 prev3 239 in
  let combined := Z.lor sub2 sub3 in
  let signed := if Z.ltb combined 128 then combined else combined - 256 in
  if Z.ltb 0 signed then 128 else 0.

(**
  [kl_is34_neon] models the NEON 3/4-byte continuation expectation bit: [VCMHS 0xE0],
  [VCMHS 0xF0], [VORR], masked by [0x80].

  Takes [prev3] ([Z]) which is the byte three positions earlier.
  Takes [prev2] ([Z]) which is the byte two positions earlier.
*)
Definition kl_is34_neon (prev3 prev2 : Z) : Z :=
  if orb (Z.leb 224 prev2) (Z.leb 240 prev3) then 128 else 0.

(**
  [lor_lt_128] proves the bitwise OR of two integers in [[0, 128)] stays strictly below
  [128].

  Takes [left] ([Z]) which is in [0, 128).
  Takes [right] ([Z]) which is in [0, 128).
*)
Lemma lor_lt_128 : forall left right,
  0 <= left < 128 ->
  0 <= right < 128 ->
  0 <= Z.lor left right < 128.
Proof.
  intros left right Hleft Hright.
  assert (Hnonneg : 0 <= Z.lor left right) by (apply Z.lor_nonneg; lia).
  split; [exact Hnonneg |].
  destruct (Z.eq_dec (Z.lor left right) 0) as [Hzero | Hnonzero]; [lia |].
  assert (Hlog : Z.log2 (Z.lor left right) < 7).
  { rewrite Z.log2_lor by lia.
    apply Z.max_lub_lt.
    - destruct (Z.eq_dec left 0) as [-> | Hl0]; [cbn; lia |].
      apply Z.log2_lt_pow2; lia.
    - destruct (Z.eq_dec right 0) as [-> | Hr0]; [cbn; lia |].
      apply Z.log2_lt_pow2; lia. }
  apply (Z.log2_lt_pow2 (Z.lor left right) 7 ltac:(lia)).
  exact Hlog.
Qed.

(**
  [lor_eq_zero_iff] proves [Z.lor left right = 0] holds iff both operands are zero when
  both are non-negative.

  Takes [left] ([Z]) which is non-negative.
  Takes [right] ([Z]) which is non-negative.
*)
Lemma lor_eq_zero_iff : forall left right,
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
  [kl_is34_avx2_eq_neon] proves AVX2's [VPSUBUSB]+[VPCMPGTB] and NEON's [VCMHS] compute
  identical 3/4-byte expectation masks for every byte pair.

  Takes [prev3] ([Z]) which is in [0, 256).
  Takes [prev2] ([Z]) which is in [0, 256).
*)
Theorem kl_is34_avx2_eq_neon : forall prev3 prev2,
  0 <= prev3 < 256 ->
  0 <= prev2 < 256 ->
  kl_is34_avx2 prev3 prev2 = kl_is34_neon prev3 prev2.
Proof.
  intros prev3 prev2 Hprev3 Hprev2.
  unfold kl_is34_avx2, kl_is34_neon, sub_usat8.
  set (sub2 := if Z.ltb prev2 223 then 0 else prev2 - 223).
  set (sub3 := if Z.ltb prev3 239 then 0 else prev3 - 239).
  assert (Hsub2 : 0 <= sub2 < 128)
    by (unfold sub2; destruct (Z.ltb_spec prev2 223); lia).
  assert (Hsub3 : 0 <= sub3 < 128)
    by (unfold sub3; destruct (Z.ltb_spec prev3 239); lia).
  pose proof (lor_lt_128 sub2 sub3 Hsub2 Hsub3) as Hlor_bd.
  replace (Z.ltb (Z.lor sub2 sub3) 128) with true
    by (symmetry; apply Z.ltb_lt; lia).
  destruct (Z.ltb_spec 0 (Z.lor sub2 sub3)) as [Hpos | Hzero].
  - destruct (orb (Z.leb 224 prev2) (Z.leb 240 prev3)) eqn:Hor; [reflexivity |].
    apply orb_false_iff in Hor as [Hlt2 Hlt3].
    apply Z.leb_gt in Hlt2.
    apply Z.leb_gt in Hlt3.
    assert (Hs2 : sub2 = 0)
      by (unfold sub2; destruct (Z.ltb_spec prev2 223); lia).
    assert (Hs3 : sub3 = 0)
      by (unfold sub3; destruct (Z.ltb_spec prev3 239); lia).
    rewrite Hs2, Hs3 in Hpos.
    cbn in Hpos.
    lia.
  - assert (Hlor0 : Z.lor sub2 sub3 = 0) by lia.
    apply lor_eq_zero_iff in Hlor0 as [Hs2 Hs3]; try lia.
    assert (Hlt2 : Z.leb 224 prev2 = false)
      by (apply Z.leb_gt; unfold sub2 in Hs2;
          destruct (Z.ltb_spec prev2 223); lia).
    assert (Hlt3 : Z.leb 240 prev3 = false)
      by (apply Z.leb_gt; unfold sub3 in Hs3;
          destruct (Z.ltb_spec prev3 239); lia).
    rewrite Hlt2, Hlt3.
    reflexivity.
Qed.

(**
  [kl_step_err] computes the Keiser-Lemire error byte at one stream position using the
  exact RODATA lookup tables.

  Takes [prev3] ([Z]) which is the byte at offset [-3].
  Takes [prev2] ([Z]) which is the byte at offset [-2].
  Takes [prev1] ([Z]) which is the byte at offset [-1].
  Takes [curr] ([Z]) which is the current byte.
*)
Definition kl_step_err (prev3 prev2 prev1 curr : Z) : Z :=
  Z.lxor (kl_err2_byte prev1 curr) (kl_is34_neon prev3 prev2).

(**
  [kl_step_ok] reports whether [kl_step_err prev3 prev2 prev1 curr = 0].

  Takes [prev3] ([Z]) which is the byte at offset [-3].
  Takes [prev2] ([Z]) which is the byte at offset [-2].
  Takes [prev1] ([Z]) which is the byte at offset [-1].
  Takes [curr] ([Z]) which is the current byte.
*)
Definition kl_step_ok (prev3 prev2 prev1 curr : Z) : bool :=
  Z.eqb (kl_step_err prev3 prev2 prev1 curr) 0.

(**
  [incomplete_tail_err] models the trailing-byte check performed by [utf8Incomplete32<>]
  (bytes 29..31 = [239, 223, 191]) and [utf8TablesNEON<>] (bytes 61..63 = [239, 223,
  191]).

  Takes [prev3] ([Z]) which is the third-to-last byte.
  Takes [prev2] ([Z]) which is the second-to-last byte.
  Takes [prev1] ([Z]) which is the final byte.
*)
Definition incomplete_tail_err (prev3 prev2 prev1 : Z) : bool :=
  let thresh3 := nth 29 utf8Incomplete32_bytes 0 in
  let thresh2 := nth 30 utf8Incomplete32_bytes 0 in
  let thresh1 := nth 31 utf8Incomplete32_bytes 0 in
  orb (orb (Z.ltb thresh3 prev3) (Z.ltb thresh2 prev2)) (Z.ltb thresh1 prev1).

(**
  [kl_stream_aux] validates a byte suffix starting from sliding context [(prev3, prev2,
  prev1)], returning [true] iff every step error is zero and the final context is not
  flagged by [incomplete_tail_err].

  Takes [prev3] ([Z]) which is the byte three positions earlier.
  Takes [prev2] ([Z]) which is the byte two positions earlier.
  Takes [prev1] ([Z]) which is the previous byte.
  Takes [bytes] ([list Z]) which holds the remaining bytes.
*)
Fixpoint kl_stream_aux (prev3 prev2 prev1 : Z) (bytes : list Z) : bool :=
  match bytes with
  | [] => negb (incomplete_tail_err prev3 prev2 prev1)
  | curr :: rest =>
      kl_step_ok prev3 prev2 prev1 curr &&
      kl_stream_aux prev2 prev1 curr rest
  end.

(**
  [kl_valid_stream] validates a complete byte stream starting from zero initial context
  [(0, 0, 0)].

  Takes [bytes] ([list Z]) which holds the input bytes.
*)
Definition kl_valid_stream (bytes : list Z) : bool :=
  kl_stream_aux 0 0 0 bytes.

(**
  [is_cont] states that [byte_val] is a UTF-8 continuation byte ([0x80..0xBF]).

  Takes [byte_val] ([Z]) which is a byte value.
*)
Definition is_cont (byte_val : Z) : Prop :=
  128 <= byte_val <= 191.

(**
  [rfc3629_1byte] specifies a valid 1-byte ASCII UTF-8 rune ([U+0000..U+007F]).

  Takes [byte0] ([Z]) which is the byte.
*)
Definition rfc3629_1byte (byte0 : Z) : Prop :=
  0 <= byte0 <= 127.

(**
  [rfc3629_2byte] specifies a valid 2-byte UTF-8 rune ([U+0080..U+07FF]), excluding
  overlongs [0xC0..0xC1].

  Takes [byte0] ([Z]) which is the lead byte.
  Takes [byte1] ([Z]) which is the continuation byte.
*)
Definition rfc3629_2byte (byte0 byte1 : Z) : Prop :=
  194 <= byte0 <= 223 /\ is_cont byte1.

(**
  [rfc3629_3byte] specifies a valid 3-byte UTF-8 rune ([U+0800..U+D7FF] and
  [U+E000..U+FFFF]), excluding overlongs [E0 80..9F] and UTF-16 surrogates [ED A0..BF].

  Takes [byte0] ([Z]) which is the lead byte.
  Takes [byte1] ([Z]) which is the second byte.
  Takes [byte2] ([Z]) which is the third byte.
*)
Definition rfc3629_3byte (byte0 byte1 byte2 : Z) : Prop :=
  ((byte0 = 224 /\ 160 <= byte1 <= 191) \/
   (225 <= byte0 <= 236 /\ is_cont byte1) \/
   (byte0 = 237 /\ 128 <= byte1 <= 159) \/
   (238 <= byte0 <= 239 /\ is_cont byte1)) /\
  is_cont byte2.

(**
  [rfc3629_4byte] specifies a valid 4-byte UTF-8 rune ([U+10000..U+10FFFF]), excluding
  overlongs [F0 80..8F] and values above [U+10FFFF].

  Takes [byte0] ([Z]) which is the lead byte.
  Takes [byte1] ([Z]) which is the second byte.
  Takes [byte2] ([Z]) which is the third byte.
  Takes [byte3] ([Z]) which is the fourth byte.
*)
Definition rfc3629_4byte (byte0 byte1 byte2 byte3 : Z) : Prop :=
  ((byte0 = 240 /\ 144 <= byte1 <= 191) \/
   (241 <= byte0 <= 243 /\ is_cont byte1) \/
   (byte0 = 244 /\ 128 <= byte1 <= 143)) /\
  is_cont byte2 /\ is_cont byte3.

(**
  [rfc3629_valid] is the inductive grammar of valid RFC 3629 UTF-8 byte streams formed
  by concatenating valid 1-, 2-, 3-, and 4-byte runes.
*)
Inductive rfc3629_valid : list Z -> Prop :=
(**
  [RFC_Nil] accepts the empty byte stream.
*)
| RFC_Nil : rfc3629_valid []
(**
  [RFC_One] prepends one valid 1-byte ASCII rune.
*)
| RFC_One : forall byte0 rest,
    rfc3629_1byte byte0 ->
    rfc3629_valid rest ->
    rfc3629_valid (byte0 :: rest)
(**
  [RFC_Two] prepends one valid 2-byte rune.
*)
| RFC_Two : forall byte0 byte1 rest,
    rfc3629_2byte byte0 byte1 ->
    rfc3629_valid rest ->
    rfc3629_valid (byte0 :: byte1 :: rest)
(**
  [RFC_Three] prepends one valid 3-byte rune.
*)
| RFC_Three : forall byte0 byte1 byte2 rest,
    rfc3629_3byte byte0 byte1 byte2 ->
    rfc3629_valid rest ->
    rfc3629_valid (byte0 :: byte1 :: byte2 :: rest)
(**
  [RFC_Four] prepends one valid 4-byte rune.
*)
| RFC_Four : forall byte0 byte1 byte2 byte3 rest,
    rfc3629_4byte byte0 byte1 byte2 byte3 ->
    rfc3629_valid rest ->
    rfc3629_valid (byte0 :: byte1 :: byte2 :: byte3 :: rest).

(**
  [nibbles16] lists all 16 4-bit nibble values [0..15] as [Z].
*)
Definition nibbles16 : list Z :=
  [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15]%Z.

(**
  [forallb_nibbles16] extracts a bounded quantifier over [0 <= nibble < 16] from
  [forallb pred nibbles16 = true].

  Takes [pred] ([Z -> bool]) which is the nibble predicate.
*)
Lemma forallb_nibbles16 : forall pred,
  forallb pred nibbles16 = true ->
  forall nibble, 0 <= nibble < 16 -> pred nibble = true.
Proof.
  intros pred Hfa nibble Hnibble.
  rewrite forallb_forall in Hfa.
  apply Hfa.
  unfold nibbles16.
  assert (Hcases :
    nibble = 0 \/ nibble = 1 \/ nibble = 2 \/ nibble = 3 \/
    nibble = 4 \/ nibble = 5 \/ nibble = 6 \/ nibble = 7 \/
    nibble = 8 \/ nibble = 9 \/ nibble = 10 \/ nibble = 11 \/
    nibble = 12 \/ nibble = 13 \/ nibble = 14 \/ nibble = 15) by lia.
  repeat (destruct Hcases as [-> | Hcases]; [cbn; tauto |]).
  subst.
  cbn.
  tauto.
Qed.

(**
  [byte_nibbles_bounds] bounds the high and low nibbles of any byte.

  Takes [byte_val] ([Z]) which is in [0, 256).
*)
Lemma byte_nibbles_bounds : forall byte_val,
  0 <= byte_val < 256 ->
  0 <= byte_val / 16 < 16 /\
  0 <= byte_val mod 16 < 16 /\
  byte_val = 16 * (byte_val / 16) + byte_val mod 16.
Proof.
  intros byte_val Hbyte.
  pose proof (Z.div_mod byte_val 16 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound byte_val 16 ltac:(lia)) as Hmod.
  lia.
Qed.

(**
  [clean_ctx] is the sliding-window boundary invariant held at stream start and after
  every complete UTF-8 rune: [prev3 < 0xF0], [prev2 < 0xE0], and [prev1 < 0xC0].

  Takes [prev3] ([Z]) which is the byte at offset [-3].
  Takes [prev2] ([Z]) which is the byte at offset [-2].
  Takes [prev1] ([Z]) which is the byte at offset [-1].
*)
Definition clean_ctx (prev3 prev2 prev1 : Z) : Prop :=
  0 <= prev3 < 240 /\ 0 <= prev2 < 224 /\ 0 <= prev1 < 192.

(**
  [clean_ctx_iff_not_incomplete] proves [incomplete_tail_err] rejects a context iff it
  violates [clean_ctx].

  Takes [prev3] ([Z]) which is in [0, 256).
  Takes [prev2] ([Z]) which is in [0, 256).
  Takes [prev1] ([Z]) which is in [0, 256).
*)
Lemma clean_ctx_iff_not_incomplete : forall prev3 prev2 prev1,
  0 <= prev3 < 256 ->
  0 <= prev2 < 256 ->
  0 <= prev1 < 256 ->
  (negb (incomplete_tail_err prev3 prev2 prev1) = true <->
   clean_ctx prev3 prev2 prev1).
Proof.
  intros prev3 prev2 prev1 Hprev3 Hprev2 Hprev1.
  unfold incomplete_tail_err, clean_ctx.
  change (nth 29 utf8Incomplete32_bytes 0) with 239.
  change (nth 30 utf8Incomplete32_bytes 0) with 223.
  change (nth 31 utf8Incomplete32_bytes 0) with 191.
  rewrite negb_true_iff.
  rewrite !orb_false_iff.
  rewrite !Z.ltb_ge.
  lia.
Qed.

(**
  [kl_clean_nibs_check] verifies by reflection over all clean-context nibbles
  ([prev_high in 0..11], [prev_low in 0..15], [curr_high in 0..15]) that [kl_err2_nibs =
  0] iff [curr_high < 8 \/ 12 <= curr_high].
*)
Lemma kl_clean_nibs_check :
  forallb
    (fun prev_high =>
       forallb
         (fun prev_low =>
            forallb
              (fun curr_high =>
                 Bool.eqb
                   (Z.eqb (kl_err2_nibs prev_high prev_low curr_high) 0)
                   (orb (Z.ltb curr_high 8) (Z.leb 12 curr_high)))
              nibbles16)
         nibbles16)
    [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11]%Z = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kl_step_clean_iff] lifts [kl_clean_nibs_check] to any clean context and next byte.

  Takes [prev3] ([Z]) which satisfies [prev3 < 240].
  Takes [prev2] ([Z]) which satisfies [prev2 < 224].
  Takes [prev1] ([Z]) which satisfies [prev1 < 192].
  Takes [curr] ([Z]) which is the next byte in [0, 256).
*)
Lemma kl_step_clean_iff : forall prev3 prev2 prev1 curr,
  clean_ctx prev3 prev2 prev1 ->
  0 <= curr < 256 ->
  (kl_step_ok prev3 prev2 prev1 curr = true <-> curr < 128 \/ 192 <= curr).
Proof.
  intros prev3 prev2 prev1 curr [Hprev3 [Hprev2 Hprev1]] Hcurr.
  unfold kl_step_ok, kl_step_err, kl_is34_neon, kl_err2_byte.
  replace (Z.leb 224 prev2) with false by (symmetry; apply Z.leb_gt; lia).
  replace (Z.leb 240 prev3) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Z.lxor_0_r.
  pose proof (byte_nibbles_bounds prev1 ltac:(lia)) as [Hph [Hpl Hpbd]].
  pose proof (byte_nibbles_bounds curr Hcurr) as [Hch [Hcl Hcbd]].
  assert (Hstep1 :
    forallb
      (fun prev_low =>
         forallb
           (fun curr_high =>
              Bool.eqb (Z.eqb (kl_err2_nibs (prev1 / 16) prev_low curr_high) 0)
                       (orb (Z.ltb curr_high 8) (Z.leb 12 curr_high)))
           nibbles16)
      nibbles16 = true).
  { pose proof kl_clean_nibs_check as Hfa.
    rewrite forallb_forall in Hfa.
    apply Hfa.
    assert (Hcases :
      prev1 / 16 = 0 \/ prev1 / 16 = 1 \/ prev1 / 16 = 2 \/ prev1 / 16 = 3 \/
      prev1 / 16 = 4 \/ prev1 / 16 = 5 \/ prev1 / 16 = 6 \/ prev1 / 16 = 7 \/
      prev1 / 16 = 8 \/ prev1 / 16 = 9 \/ prev1 / 16 = 10 \/ prev1 / 16 = 11)
      by lia.
    repeat (destruct Hcases as [-> | Hcases]; [cbn; tauto |]).
    rewrite Hcases.
    cbn.
    tauto. }
  pose proof (forallb_nibbles16 _ Hstep1 (prev1 mod 16) Hpl) as Hstep2.
  pose proof (forallb_nibbles16 _ Hstep2 (curr / 16) Hch) as Hstep3.
  apply Bool.eqb_prop in Hstep3.
  rewrite Hstep3.
  clear Hstep1 Hstep2 Hstep3.
  rewrite orb_true_iff, Z.ltb_lt, Z.leb_le.
  set (q_curr := curr / 16) in *.
  set (r_curr := curr mod 16) in *.
  lia.
Qed.

(**
  [kl_lead2_nibs_check] verifies by reflection over 2-byte lead nibbles ([prev_high in
  12..13], [prev_low in 0..15], [curr_high in 0..15]) that [kl_err2_nibs = 0] iff valid
  RFC 3629 2-byte lead and continuation.
*)
Lemma kl_lead2_nibs_check :
  forallb
    (fun prev_high =>
       forallb
         (fun prev_low =>
            forallb
              (fun curr_high =>
                 Bool.eqb
                   (Z.eqb (kl_err2_nibs prev_high prev_low curr_high) 0)
                   (andb (orb (andb (Z.eqb prev_high 12) (Z.leb 2 prev_low))
                              (Z.eqb prev_high 13))
                         (andb (Z.leb 8 curr_high) (Z.leb curr_high 11))))
              nibbles16)
         nibbles16)
    [12; 13]%Z = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kl_lead2_iff] lifts [kl_lead2_nibs_check] to any clean context before a 2-byte lead
  byte.

  Takes [prev2] ([Z]) which satisfies [prev2 < 240].
  Takes [prev1] ([Z]) which satisfies [prev1 < 224].
  Takes [lead] ([Z]) which is the lead byte in [192, 224).
  Takes [second] ([Z]) which is the second byte in [0, 256).
*)
Lemma kl_lead2_iff : forall prev2 prev1 lead second,
  0 <= prev2 < 240 ->
  0 <= prev1 < 224 ->
  192 <= lead < 224 ->
  0 <= second < 256 ->
  (kl_step_ok prev2 prev1 lead second = true <-> rfc3629_2byte lead second).
Proof.
  intros prev2 prev1 lead second Hprev2 Hprev1 Hlead Hsecond.
  unfold kl_step_ok, kl_step_err, kl_is34_neon, kl_err2_byte.
  replace (Z.leb 224 prev1) with false by (symmetry; apply Z.leb_gt; lia).
  replace (Z.leb 240 prev2) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Z.lxor_0_r.
  pose proof (byte_nibbles_bounds lead ltac:(lia)) as [Hlh [Hll Hlbd]].
  pose proof (byte_nibbles_bounds second Hsecond) as [Hsh [Hsl Hsbd]].
  assert (Hcases : lead / 16 = 12 \/ lead / 16 = 13) by lia.
  assert (Hstep1 :
    forallb
      (fun prev_low =>
         forallb
           (fun curr_high =>
              Bool.eqb (Z.eqb (kl_err2_nibs (lead / 16) prev_low curr_high) 0)
                (andb (orb (andb (Z.eqb (lead / 16) 12) (Z.leb 2 prev_low))
                           (Z.eqb (lead / 16) 13))
                      (andb (Z.leb 8 curr_high) (Z.leb curr_high 11))))
           nibbles16)
      nibbles16 = true).
  { pose proof kl_lead2_nibs_check as Hfa.
    rewrite forallb_forall in Hfa.
    apply Hfa.
    destruct Hcases as [-> | ->]; cbn; tauto. }
  pose proof (forallb_nibbles16 _ Hstep1 (lead mod 16) Hll) as Hstep2.
  pose proof (forallb_nibbles16 _ Hstep2 (second / 16) Hsh) as Hstep3.
  apply Bool.eqb_prop in Hstep3.
  rewrite Hstep3.
  clear Hstep1 Hstep2 Hstep3.
  unfold rfc3629_2byte, is_cont.
  rewrite !andb_true_iff, !orb_true_iff, !andb_true_iff, !Z.eqb_eq, !Z.leb_le.
  set (q_lead := lead / 16) in *.
  set (r_lead := lead mod 16) in *.
  set (q_sec := second / 16) in *.
  set (r_sec := second mod 16) in *.
  split.
  - intros [[[Hq Hr] | Hq] Hcont]; lia.
  - intros [Hrange Hcont].
    split; [| lia].
    destruct Hcases; [left | right]; lia.
Qed.

(**
  [kl_lead3_nibs_check] verifies by reflection over 3-byte lead nibbles ([prev_high =
  14], [prev_low in 0..15], [curr_high in 0..15]) that [kl_err2_nibs 14 prev_low
  curr_high = 0] iff valid RFC 3629 3-byte second-byte nibble range.
*)
Lemma kl_lead3_nibs_check :
  forallb
    (fun prev_low =>
       forallb
         (fun curr_high =>
            Bool.eqb
              (Z.eqb (kl_err2_nibs 14 prev_low curr_high) 0)
              (orb (andb (Z.eqb prev_low 0)
                         (andb (Z.leb 10 curr_high) (Z.leb curr_high 11)))
              (orb (andb (Z.eqb prev_low 13)
                         (andb (Z.leb 8 curr_high) (Z.leb curr_high 9)))
                   (andb (andb (negb (Z.eqb prev_low 0))
                               (negb (Z.eqb prev_low 13)))
                         (andb (Z.leb 8 curr_high) (Z.leb curr_high 11))))))
         nibbles16)
    nibbles16 = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kl_cont_expect_nibs_check] verifies by reflection over continuation nibbles
  ([prev_high in 8..11], [prev_low in 0..15], [curr_high in 0..15]) that when a 3/4-byte
  continuation is expected ([is34 = 128]), the error byte vanishes iff [8 <= curr_high
  <= 11].
*)
Lemma kl_cont_expect_nibs_check :
  forallb
    (fun prev_high =>
       forallb
         (fun prev_low =>
            forallb
              (fun curr_high =>
                 Bool.eqb
                   (Z.eqb (Z.lxor (kl_err2_nibs prev_high prev_low curr_high) 128) 0)
                   (andb (Z.leb 8 curr_high) (Z.leb curr_high 11)))
              nibbles16)
         nibbles16)
    [8; 9; 10; 11]%Z = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kl_cont_expect_iff] lifts [kl_cont_expect_nibs_check] to any context expecting a
  continuation ([prev2 >= 224 \/ prev3 >= 240]) after a continuation byte.

  Takes [prev3] ([Z]) which is at offset [-3].
  Takes [prev2] ([Z]) which is at offset [-2].
  Takes [cont1] ([Z]) which is a continuation byte in [128, 192).
  Takes [next_byte] ([Z]) which is the next byte in [0, 256).
*)
Lemma kl_cont_expect_iff : forall prev3 prev2 cont1 next_byte,
  (224 <= prev2 \/ 240 <= prev3) ->
  is_cont cont1 ->
  0 <= next_byte < 256 ->
  (kl_step_ok prev3 prev2 cont1 next_byte = true <-> is_cont next_byte).
Proof.
  intros prev3 prev2 cont1 next_byte Hexp Hcont1 Hnext.
  unfold is_cont in *.
  unfold kl_step_ok, kl_step_err, kl_is34_neon, kl_err2_byte.
  assert (Hor : orb (Z.leb 224 prev2) (Z.leb 240 prev3) = true).
  { apply orb_true_iff.
    destruct Hexp; [left | right]; apply Z.leb_le; lia. }
  rewrite Hor.
  pose proof (byte_nibbles_bounds cont1 ltac:(lia)) as [Hch [Hcl Hcbd]].
  pose proof (byte_nibbles_bounds next_byte Hnext) as [Hnh [Hnl Hnbd]].
  assert (Hcases :
    cont1 / 16 = 8 \/ cont1 / 16 = 9 \/ cont1 / 16 = 10 \/ cont1 / 16 = 11)
    by lia.
  assert (Hstep1 :
    forallb
      (fun prev_low =>
         forallb
           (fun curr_high =>
              Bool.eqb
                (Z.eqb (Z.lxor (kl_err2_nibs (cont1 / 16) prev_low curr_high) 128) 0)
                (andb (Z.leb 8 curr_high) (Z.leb curr_high 11)))
           nibbles16)
      nibbles16 = true).
  { pose proof kl_cont_expect_nibs_check as Hfa.
    rewrite forallb_forall in Hfa.
    apply Hfa.
    destruct Hcases as [-> | [-> | [-> | ->]]]; cbn; tauto. }
  pose proof (forallb_nibbles16 _ Hstep1 (cont1 mod 16) Hcl) as Hstep2.
  pose proof (forallb_nibbles16 _ Hstep2 (next_byte / 16) Hnh) as Hstep3.
  apply Bool.eqb_prop in Hstep3.
  rewrite Hstep3.
  clear Hstep1 Hstep2 Hstep3.
  rewrite andb_true_iff, !Z.leb_le.
  set (q_next := next_byte / 16) in *.
  set (r_next := next_byte mod 16) in *.
  lia.
Qed.

(**
  [kl_lead3_b1_iff] converts the reflected 3-byte nibble predicate into the RFC 3629
  byte-range disjunction using pure linear integer arithmetic.

  Takes [lead] ([Z]) which is in [224, 240).
  Takes [second] ([Z]) which is in [0, 256).
*)
Lemma kl_lead3_b1_iff : forall lead second,
  224 <= lead < 240 ->
  0 <= second < 256 ->
  (orb (andb (Z.eqb (lead mod 16) 0)
             (andb (Z.leb 10 (second / 16)) (Z.leb (second / 16) 11)))
   (orb (andb (Z.eqb (lead mod 16) 13)
              (andb (Z.leb 8 (second / 16)) (Z.leb (second / 16) 9)))
        (andb (andb (negb (Z.eqb (lead mod 16) 0))
                    (negb (Z.eqb (lead mod 16) 13)))
              (andb (Z.leb 8 (second / 16)) (Z.leb (second / 16) 11)))) = true <->
   ((lead = 224 /\ 160 <= second <= 191) \/
    (225 <= lead <= 236 /\ is_cont second) \/
    (lead = 237 /\ 128 <= second <= 159) \/
    (238 <= lead <= 239 /\ is_cont second))).
Proof.
  intros lead second Hlead Hsecond.
  pose proof (byte_nibbles_bounds lead ltac:(lia)) as [Hlh [Hll Hlbd]].
  pose proof (byte_nibbles_bounds second Hsecond) as [Hsh [Hsl Hsbd]].
  set (q_lead := lead / 16) in *.
  set (r_lead := lead mod 16) in *.
  set (q_sec := second / 16) in *.
  set (r_sec := second mod 16) in *.
  assert (Hq_lead : q_lead = 14) by lia.
  unfold is_cont.
  rewrite !orb_true_iff, !andb_true_iff, !negb_true_iff, !Z.eqb_eq,
          !Z.eqb_neq, !Z.leb_le.
  split.
  - intros [[Hr Hq] | [[Hr Hq] | [[Hr0 Hr13] Hq]]].
    + left.
      lia.
    + right. right. left.
      lia.
    + destruct (Z.lt_ge_cases r_lead 13).
      * right. left.
        lia.
      * right. right. right.
        lia.
  - intros [[Hl Hs] | [[Hl Hs] | [[Hl Hs] | [Hl Hs]]]].
    + left.
      lia.
    + right. right.
      lia.
    + right. left.
      lia.
    + right. right.
      lia.
Qed.

(**
  [kl_lead3_iff] proves the two Keiser-Lemire steps following a 3-byte lead succeed iff
  [rfc3629_3byte lead second third] holds.

  Takes [prev2] ([Z]) which satisfies [prev2 < 240].
  Takes [prev1] ([Z]) which satisfies [prev1 < 224].
  Takes [lead] ([Z]) which is the lead byte in [224, 240).
  Takes [second] ([Z]) which is the second byte in [0, 256).
  Takes [third] ([Z]) which is the third byte in [0, 256).
*)
Lemma kl_lead3_iff : forall prev2 prev1 lead second third,
  0 <= prev2 < 240 ->
  0 <= prev1 < 224 ->
  224 <= lead < 240 ->
  0 <= second < 256 ->
  0 <= third < 256 ->
  (kl_step_ok prev2 prev1 lead second = true /\
   kl_step_ok prev1 lead second third = true <->
   rfc3629_3byte lead second third).
Proof.
  intros prev2 prev1 lead second third Hprev2 Hprev1 Hlead Hsecond Hthird.
  assert (Hstep1_eq :
    kl_step_ok prev2 prev1 lead second =
    Z.eqb (kl_err2_nibs 14 (lead mod 16) (second / 16)) 0).
  { unfold kl_step_ok, kl_step_err, kl_is34_neon, kl_err2_byte.
    replace (Z.leb 224 prev1) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb 240 prev2) with false by (symmetry; apply Z.leb_gt; lia).
    rewrite Z.lxor_0_r.
    pose proof (byte_nibbles_bounds lead ltac:(lia)) as [_ [Hll Hlbd]].
    replace (lead / 16) with 14 by lia.
    reflexivity. }
  pose proof (byte_nibbles_bounds lead ltac:(lia)) as [_ [Hll _]].
  pose proof (byte_nibbles_bounds second Hsecond) as [Hsh _].
  pose proof (forallb_nibbles16 _ kl_lead3_nibs_check (lead mod 16) Hll) as Hf1.
  pose proof (forallb_nibbles16 _ Hf1 (second / 16) Hsh) as Hf2.
  apply Bool.eqb_prop in Hf2.
  rewrite Hstep1_eq, Hf2.
  clear Hstep1_eq Hf1 Hf2 Hll Hsh.
  rewrite (kl_lead3_b1_iff lead second Hlead Hsecond).
  assert (Hexp : 224 <= lead \/ 240 <= prev1) by lia.
  unfold rfc3629_3byte.
  split.
  - intros [Hs1 Hs2].
    assert (Hsec_cont : is_cont second).
    { destruct Hs1 as [[_ H] | [[_ H] | [[_ H] | [_ H]]]];
        unfold is_cont in *; lia. }
    rewrite (kl_cont_expect_iff prev1 lead second third Hexp Hsec_cont Hthird)
      in Hs2.
    split; assumption.
  - intros [Hs1 Hs2].
    assert (Hsec_cont : is_cont second).
    { destruct Hs1 as [[_ H] | [[_ H] | [[_ H] | [_ H]]]];
        unfold is_cont in *; lia. }
    split; [exact Hs1 |].
    apply (kl_cont_expect_iff prev1 lead second third Hexp Hsec_cont Hthird).
    exact Hs2.
Qed.

(**
  [kl_lead4_nibs_check] verifies by reflection over 4-byte lead nibbles ([prev_high =
  15], [prev_low in 0..15], [curr_high in 0..15]) that [kl_err2_nibs 15 prev_low
  curr_high = 0] iff valid RFC 3629 4-byte second-byte nibble range.
*)
Lemma kl_lead4_nibs_check :
  forallb
    (fun prev_low =>
       forallb
         (fun curr_high =>
            Bool.eqb
              (Z.eqb (kl_err2_nibs 15 prev_low curr_high) 0)
              (orb (andb (Z.eqb prev_low 0)
                         (andb (Z.leb 9 curr_high) (Z.leb curr_high 11)))
              (orb (andb (andb (Z.leb 1 prev_low) (Z.leb prev_low 3))
                         (andb (Z.leb 8 curr_high) (Z.leb curr_high 11)))
                   (andb (Z.eqb prev_low 4) (Z.eqb curr_high 8)))))
         nibbles16)
    nibbles16 = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kl_lead4_b1_iff] converts the reflected 4-byte nibble predicate into the RFC 3629
  byte-range disjunction using pure linear integer arithmetic.

  Takes [lead] ([Z]) which is in [240, 256).
  Takes [second] ([Z]) which is in [0, 256).
*)
Lemma kl_lead4_b1_iff : forall lead second,
  240 <= lead < 256 ->
  0 <= second < 256 ->
  (orb (andb (Z.eqb (lead mod 16) 0)
             (andb (Z.leb 9 (second / 16)) (Z.leb (second / 16) 11)))
   (orb (andb (andb (Z.leb 1 (lead mod 16)) (Z.leb (lead mod 16) 3))
              (andb (Z.leb 8 (second / 16)) (Z.leb (second / 16) 11)))
        (andb (Z.eqb (lead mod 16) 4) (Z.eqb (second / 16) 8))) = true <->
   ((lead = 240 /\ 144 <= second <= 191) \/
    (241 <= lead <= 243 /\ is_cont second) \/
    (lead = 244 /\ 128 <= second <= 143))).
Proof.
  intros lead second Hlead Hsecond.
  pose proof (byte_nibbles_bounds lead ltac:(lia)) as [Hlh [Hll Hlbd]].
  pose proof (byte_nibbles_bounds second Hsecond) as [Hsh [Hsl Hsbd]].
  set (q_lead := lead / 16) in *.
  set (r_lead := lead mod 16) in *.
  set (q_sec := second / 16) in *.
  set (r_sec := second mod 16) in *.
  assert (Hq_lead : q_lead = 15) by lia.
  unfold is_cont.
  rewrite !orb_true_iff, !andb_true_iff, !Z.eqb_eq, !Z.leb_le.
  split.
  - intros [[Hr Hq] | [[Hr Hq] | [Hr Hq]]].
    + left.
      lia.
    + right. left.
      lia.
    + right. right.
      lia.
  - intros [[Hl Hs] | [[Hl Hs] | [Hl Hs]]].
    + left.
      lia.
    + right. left.
      lia.
    + right. right.
      lia.
Qed.

(**
  [kl_lead4_iff] proves the three Keiser-Lemire steps following a 4-byte lead succeed
  iff [rfc3629_4byte lead second third fourth] holds.

  Takes [prev2] ([Z]) which satisfies [prev2 < 240].
  Takes [prev1] ([Z]) which satisfies [prev1 < 224].
  Takes [lead] ([Z]) which is the lead byte in [240, 256).
  Takes [second] ([Z]) which is the second byte in [0, 256).
  Takes [third] ([Z]) which is the third byte in [0, 256).
  Takes [fourth] ([Z]) which is the fourth byte in [0, 256).
*)
Lemma kl_lead4_iff : forall prev2 prev1 lead second third fourth,
  0 <= prev2 < 240 ->
  0 <= prev1 < 224 ->
  240 <= lead < 256 ->
  0 <= second < 256 ->
  0 <= third < 256 ->
  0 <= fourth < 256 ->
  (kl_step_ok prev2 prev1 lead second = true /\
   kl_step_ok prev1 lead second third = true /\
   kl_step_ok lead second third fourth = true <->
   rfc3629_4byte lead second third fourth).
Proof.
  intros prev2 prev1 lead second third fourth
    Hprev2 Hprev1 Hlead Hsecond Hthird Hfourth.
  assert (Hstep1_eq :
    kl_step_ok prev2 prev1 lead second =
    Z.eqb (kl_err2_nibs 15 (lead mod 16) (second / 16)) 0).
  { unfold kl_step_ok, kl_step_err, kl_is34_neon, kl_err2_byte.
    replace (Z.leb 224 prev1) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb 240 prev2) with false by (symmetry; apply Z.leb_gt; lia).
    rewrite Z.lxor_0_r.
    pose proof (byte_nibbles_bounds lead ltac:(lia)) as [_ [Hll Hlbd]].
    replace (lead / 16) with 15 by lia.
    reflexivity. }
  pose proof (byte_nibbles_bounds lead ltac:(lia)) as [_ [Hll _]].
  pose proof (byte_nibbles_bounds second Hsecond) as [Hsh _].
  pose proof (forallb_nibbles16 _ kl_lead4_nibs_check (lead mod 16) Hll) as Hf1.
  pose proof (forallb_nibbles16 _ Hf1 (second / 16) Hsh) as Hf2.
  apply Bool.eqb_prop in Hf2.
  rewrite Hstep1_eq, Hf2.
  clear Hstep1_eq Hf1 Hf2 Hll Hsh.
  rewrite (kl_lead4_b1_iff lead second Hlead Hsecond).
  assert (Hexp1 : 224 <= lead \/ 240 <= prev1) by lia.
  assert (Hexp2 : 224 <= second \/ 240 <= lead) by lia.
  unfold rfc3629_4byte.
  split.
  - intros [Hs1 [Hs2 Hs3]].
    assert (Hsec_cont : is_cont second).
    { destruct Hs1 as [[_ H] | [[_ H] | [_ H]]]; unfold is_cont in *; lia. }
    rewrite (kl_cont_expect_iff prev1 lead second third Hexp1 Hsec_cont Hthird)
      in Hs2.
    rewrite (kl_cont_expect_iff lead second third fourth Hexp2 Hs2 Hfourth)
      in Hs3.
    split; [exact Hs1 | split; assumption].
  - intros [Hs1 [Hs2 Hs3]].
    assert (Hsec_cont : is_cont second).
    { destruct Hs1 as [[_ H] | [[_ H] | [_ H]]]; unfold is_cont in *; lia. }
    split; [exact Hs1 |].
    split.
    + apply (kl_cont_expect_iff prev1 lead second third Hexp1 Hsec_cont Hthird).
      exact Hs2.
    + apply (kl_cont_expect_iff lead second third fourth Hexp2 Hs2 Hfourth).
      exact Hs3.
Qed.

(**
  [rfc3629_3byte_bounds] extracts simple range bounds from [rfc3629_3byte].

  Takes [byte0] ([Z]) which is the lead byte.
  Takes [byte1] ([Z]) which is the second byte.
  Takes [byte2] ([Z]) which is the third byte.
*)
Lemma rfc3629_3byte_bounds : forall byte0 byte1 byte2,
  rfc3629_3byte byte0 byte1 byte2 ->
  224 <= byte0 < 240 /\ 128 <= byte1 < 192 /\ 128 <= byte2 < 192.
Proof.
  intros byte0 byte1 byte2 [[[Ha Hb] | [[Ha Hb] | [[Ha Hb] | [Ha Hb]]]] Hc];
    unfold is_cont in *; lia.
Qed.

(**
  [rfc3629_4byte_bounds] extracts simple range bounds from [rfc3629_4byte].

  Takes [byte0] ([Z]) which is the lead byte.
  Takes [byte1] ([Z]) which is the second byte.
  Takes [byte2] ([Z]) which is the third byte.
  Takes [byte3] ([Z]) which is the fourth byte.
*)
Lemma rfc3629_4byte_bounds : forall byte0 byte1 byte2 byte3,
  rfc3629_4byte byte0 byte1 byte2 byte3 ->
  240 <= byte0 <= 244 /\ 128 <= byte1 < 192 /\
  128 <= byte2 < 192 /\ 128 <= byte3 < 192.
Proof.
  intros byte0 byte1 byte2 byte3 [[[Ha Hb] | [[Ha Hb] | [Ha Hb]]] [Hc Hd]];
    unfold is_cont in *; lia.
Qed.

(**
  [kl_stream_aux_iff_rfc3629] proves by strong induction on stream length that starting
  from any clean context, the RODATA LUT validator accepts [bytes] iff [rfc3629_valid
  bytes] holds.

  Takes [bound] ([nat]) which upper-bounds [List.length bytes].
  Takes [bytes] ([list Z]) which holds bytes in [0, 256).
  Takes [prev3] ([Z]) which satisfies [clean_ctx prev3 prev2 prev1].
  Takes [prev2] ([Z]) which satisfies [clean_ctx prev3 prev2 prev1].
  Takes [prev1] ([Z]) which satisfies [clean_ctx prev3 prev2 prev1].
*)
Lemma kl_stream_aux_iff_rfc3629 :
  forall (bound : nat) (bytes : list Z) (prev3 prev2 prev1 : Z),
  (List.length bytes <= bound)%nat ->
  Forall (fun byte_val => 0 <= byte_val < 256) bytes ->
  clean_ctx prev3 prev2 prev1 ->
  (kl_stream_aux prev3 prev2 prev1 bytes = true <-> rfc3629_valid bytes).
Proof.
  induction bound as [|bound IH];
    intros bytes prev3 prev2 prev1 Hlength Hbytes Hctx.
  - destruct bytes as [|byte0 rest]; [| cbn in Hlength; lia].
    cbn [kl_stream_aux].
    destruct Hctx as [Hp3 [Hp2 Hp1]].
    rewrite clean_ctx_iff_not_incomplete by lia.
    split.
    + intro.
      constructor.
    + intro.
      unfold clean_ctx.
      lia.
  - destruct bytes as [|byte0 rest].
    + cbn [kl_stream_aux].
      destruct Hctx as [Hp3 [Hp2 Hp1]].
      rewrite clean_ctx_iff_not_incomplete by lia.
      split.
      * intro.
        constructor.
      * intro.
        unfold clean_ctx.
        lia.
    + inversion Hbytes as [|? ? Hb0 Hrest]; subst.
      destruct (Z.lt_ge_cases byte0 128) as [H1 | Hge128].
      * cbn [kl_stream_aux].
        rewrite andb_true_iff.
        rewrite (kl_step_clean_iff prev3 prev2 prev1 byte0 Hctx Hb0).
        assert (Hctx' : clean_ctx prev2 prev1 byte0).
        { destruct Hctx as [Hp3 [Hp2 Hp1]].
          unfold clean_ctx.
          lia. }
        rewrite (IH rest prev2 prev1 byte0 ltac:(cbn in Hlength; lia) Hrest Hctx').
        split.
        -- intros [_ Hvalid].
           apply RFC_One; [unfold rfc3629_1byte; lia | exact Hvalid].
        -- intro Hvalid.
           inversion Hvalid as
             [|? ? Hr1 Hr |? ? ? Hr2 Hr |? ? ? ? Hr3 Hr |? ? ? ? ? Hr4 Hr];
             subst.
           ++ split; [left; lia | exact Hr].
           ++ destruct Hr2 as [Hr2a _].
              lia.
           ++ apply rfc3629_3byte_bounds in Hr3.
              lia.
           ++ apply rfc3629_4byte_bounds in Hr4.
              lia.
      * destruct (Z.lt_ge_cases byte0 192) as [Hcont | Hge192].
        -- cbn [kl_stream_aux].
           rewrite andb_true_iff.
           rewrite (kl_step_clean_iff prev3 prev2 prev1 byte0 Hctx Hb0).
           split.
           ++ intros [Hbad _].
              lia.
           ++ intro Hvalid.
              inversion Hvalid as
                [|? ? Hr1 _ |? ? ? Hr2 _ |? ? ? ? Hr3 _ |? ? ? ? ? Hr4 _];
                subst.
              ** unfold rfc3629_1byte in Hr1.
                 lia.
              ** destruct Hr2 as [Hr2a _].
                 lia.
              ** apply rfc3629_3byte_bounds in Hr3.
                 lia.
              ** apply rfc3629_4byte_bounds in Hr4.
                 lia.
        -- destruct (Z.lt_ge_cases byte0 224) as [H2 | Hge224].
           ++ destruct rest as [|byte1 rest1].
              ** cbn [kl_stream_aux].
                 rewrite andb_true_iff.
                 destruct Hctx as [Hp3 [Hp2 Hp1]].
                 rewrite clean_ctx_iff_not_incomplete by lia.
                 unfold clean_ctx.
                 split.
                 --- lia.
                 --- intro Hvalid.
                     inversion Hvalid as [|? ? Hr1 _ | | |]; subst.
                     unfold rfc3629_1byte in Hr1.
                     lia.
              ** inversion Hrest as [|? ? Hb1 Hrest1]; subst.
                 cbn [kl_stream_aux].
                 rewrite !andb_true_iff.
                 rewrite (kl_step_clean_iff prev3 prev2 prev1 byte0 Hctx Hb0).
                 destruct Hctx as [Hp3 [Hp2 Hp1]].
                 rewrite (kl_lead2_iff prev2 prev1 byte0 byte1 ltac:(lia)
                            ltac:(lia) ltac:(lia) Hb1).
                 split.
                 --- intros [_ [H2ok Htail]].
                     assert (Hctx' : clean_ctx prev1 byte0 byte1)
                       by (unfold rfc3629_2byte, is_cont, clean_ctx in *; lia).
                     apply (IH rest1 prev1 byte0 byte1 ltac:(cbn in Hlength; lia)
                              Hrest1 Hctx') in Htail.
                     apply RFC_Two; assumption.
                 --- intro Hvalid.
                     inversion Hvalid as
                       [|? ? Hr1 Hr |? ? ? Hr2 Hr |? ? ? ? Hr3 Hr |? ? ? ? ? Hr4 Hr];
                       subst.
                     +++ unfold rfc3629_1byte in Hr1.
                         lia.
                     +++ assert (Hctx' : clean_ctx prev1 byte0 byte1)
                           by (unfold rfc3629_2byte, is_cont, clean_ctx in *; lia).
                         split; [right; lia |].
                         split; [exact Hr2 |].
                         apply (IH rest1 prev1 byte0 byte1 ltac:(cbn in Hlength; lia)
                                  Hrest1 Hctx').
                         exact Hr.
                     +++ apply rfc3629_3byte_bounds in Hr3.
                         lia.
                     +++ apply rfc3629_4byte_bounds in Hr4.
                         lia.
           ++ destruct (Z.lt_ge_cases byte0 240) as [H3 | H4].
              ** destruct rest as [|byte1 [|byte2 rest2]].
                 --- cbn [kl_stream_aux].
                     rewrite andb_true_iff.
                     destruct Hctx as [Hp3 [Hp2 Hp1]].
                     rewrite clean_ctx_iff_not_incomplete by lia.
                     unfold clean_ctx.
                     split.
                     +++ lia.
                     +++ intro Hvalid.
                         inversion Hvalid as [|? ? Hr1 _ | | |]; subst.
                         unfold rfc3629_1byte in Hr1.
                         lia.
                 --- inversion Hrest as [|? ? Hb1 _]; subst.
                     cbn [kl_stream_aux].
                     rewrite !andb_true_iff.
                     destruct Hctx as [Hp3 [Hp2 Hp1]].
                     rewrite clean_ctx_iff_not_incomplete by lia.
                     unfold clean_ctx.
                     split.
                     +++ lia.
                     +++ intro Hvalid.
                         inversion Hvalid as [|? ? Hr1 _ |? ? ? Hr2 _ | |]; subst.
                         *** unfold rfc3629_1byte in Hr1.
                             lia.
                         *** destruct Hr2 as [Hr2a _].
                             lia.
                 --- inversion Hrest as [|? ? Hb1 Hrest1]; subst.
                     inversion Hrest1 as [|? ? Hb2 Hrest2]; subst.
                     cbn [kl_stream_aux].
                     rewrite !andb_true_iff.
                     rewrite (kl_step_clean_iff prev3 prev2 prev1 byte0 Hctx Hb0).
                     destruct Hctx as [Hp3 [Hp2 Hp1]].
                     split.
                     +++ intros [_ [Hs1 [Hs2 Htail]]].
                         assert (H3ok : rfc3629_3byte byte0 byte1 byte2).
                         { apply (kl_lead3_iff prev2 prev1 byte0 byte1 byte2);
                             try lia; try assumption.
                           split; assumption. }
                         pose proof (rfc3629_3byte_bounds byte0 byte1 byte2 H3ok)
                           as H3b.
                         assert (Hctx' : clean_ctx byte0 byte1 byte2)
                           by (unfold clean_ctx; lia).
                         apply (IH rest2 byte0 byte1 byte2 ltac:(cbn in Hlength; lia)
                                  Hrest2 Hctx') in Htail.
                         apply RFC_Three; assumption.
                     +++ intro Hvalid.
                         inversion Hvalid as
                           [|? ? Hr1 Hr |? ? ? Hr2 Hr |? ? ? ? Hr3 Hr |? ? ? ? ? Hr4 Hr];
                           subst.
                         *** unfold rfc3629_1byte in Hr1.
                             lia.
                         *** destruct Hr2 as [Hr2a _].
                             lia.
                         *** assert (Hsteps :
                               kl_step_ok prev2 prev1 byte0 byte1 = true /\
                               kl_step_ok prev1 byte0 byte1 byte2 = true).
                             { apply (kl_lead3_iff prev2 prev1 byte0 byte1 byte2);
                                 try lia; try assumption. }
                             pose proof (rfc3629_3byte_bounds byte0 byte1 byte2 Hr3)
                               as H3b.
                             assert (Hctx' : clean_ctx byte0 byte1 byte2)
                               by (unfold clean_ctx; lia).
                             split; [right; lia |].
                             split; [exact (proj1 Hsteps) |].
                             split; [exact (proj2 Hsteps) |].
                             apply (IH rest2 byte0 byte1 byte2
                                      ltac:(cbn in Hlength; lia) Hrest2 Hctx').
                             exact Hr.
                         *** apply rfc3629_4byte_bounds in Hr4.
                             lia.
              ** destruct rest as [|byte1 [|byte2 [|byte3 rest3]]].
                 --- cbn [kl_stream_aux].
                     rewrite andb_true_iff.
                     destruct Hctx as [Hp3 [Hp2 Hp1]].
                     rewrite clean_ctx_iff_not_incomplete by lia.
                     unfold clean_ctx.
                     split.
                     +++ lia.
                     +++ intro Hvalid.
                         inversion Hvalid as [|? ? Hr1 _ | | |]; subst.
                         unfold rfc3629_1byte in Hr1.
                         lia.
                 --- inversion Hrest as [|? ? Hb1 _]; subst.
                     cbn [kl_stream_aux].
                     rewrite !andb_true_iff.
                     destruct Hctx as [Hp3 [Hp2 Hp1]].
                     rewrite clean_ctx_iff_not_incomplete by lia.
                     unfold clean_ctx.
                     split.
                     +++ lia.
                     +++ intro Hvalid.
                         inversion Hvalid as [|? ? Hr1 _ |? ? ? Hr2 _ | |]; subst.
                         *** unfold rfc3629_1byte in Hr1.
                             lia.
                         *** destruct Hr2 as [Hr2a _].
                             lia.
                 --- inversion Hrest as [|? ? Hb1 Hrest1]; subst.
                     inversion Hrest1 as [|? ? Hb2 _]; subst.
                     cbn [kl_stream_aux].
                     rewrite !andb_true_iff.
                     destruct Hctx as [Hp3 [Hp2 Hp1]].
                     rewrite clean_ctx_iff_not_incomplete by lia.
                     unfold clean_ctx.
                     split.
                     +++ lia.
                     +++ intro Hvalid.
                         inversion Hvalid as
                           [|? ? Hr1 _ |? ? ? Hr2 _ |? ? ? ? Hr3 _ |]; subst.
                         *** unfold rfc3629_1byte in Hr1.
                             lia.
                         *** destruct Hr2 as [Hr2a _].
                             lia.
                         *** apply rfc3629_3byte_bounds in Hr3.
                             lia.
                 --- inversion Hrest as [|? ? Hb1 Hrest1]; subst.
                     inversion Hrest1 as [|? ? Hb2 Hrest2]; subst.
                     inversion Hrest2 as [|? ? Hb3 Hrest3]; subst.
                     cbn [kl_stream_aux].
                     rewrite !andb_true_iff.
                     rewrite (kl_step_clean_iff prev3 prev2 prev1 byte0 Hctx Hb0).
                     destruct Hctx as [Hp3 [Hp2 Hp1]].
                     split.
                     +++ intros [_ [Hs1 [Hs2 [Hs3 Htail]]]].
                         assert (H4ok : rfc3629_4byte byte0 byte1 byte2 byte3).
                         { apply (kl_lead4_iff prev2 prev1 byte0 byte1 byte2 byte3);
                             try lia; try assumption.
                           repeat split; assumption. }
                         pose proof (rfc3629_4byte_bounds byte0 byte1 byte2 byte3 H4ok)
                           as H4b.
                         assert (Hctx' : clean_ctx byte1 byte2 byte3)
                           by (unfold clean_ctx; lia).
                         apply (IH rest3 byte1 byte2 byte3 ltac:(cbn in Hlength; lia)
                                  Hrest3 Hctx') in Htail.
                         apply RFC_Four; assumption.
                     +++ intro Hvalid.
                         inversion Hvalid as
                           [|? ? Hr1 Hr |? ? ? Hr2 Hr |? ? ? ? Hr3 Hr |? ? ? ? ? Hr4 Hr];
                           subst.
                         *** unfold rfc3629_1byte in Hr1.
                             lia.
                         *** destruct Hr2 as [Hr2a _].
                             lia.
                         *** apply rfc3629_3byte_bounds in Hr3.
                             lia.
                         *** assert (Hsteps :
                               kl_step_ok prev2 prev1 byte0 byte1 = true /\
                               kl_step_ok prev1 byte0 byte1 byte2 = true /\
                               kl_step_ok byte0 byte1 byte2 byte3 = true).
                             { apply (kl_lead4_iff prev2 prev1 byte0 byte1 byte2 byte3);
                                 try lia; try assumption. }
                             pose proof (rfc3629_4byte_bounds byte0 byte1 byte2 byte3 Hr4)
                               as H4b.
                             assert (Hctx' : clean_ctx byte1 byte2 byte3)
                               by (unfold clean_ctx; lia).
                             split; [right; lia |].
                             split; [exact (proj1 Hsteps) |].
                             split; [exact (proj1 (proj2 Hsteps)) |].
                             split; [exact (proj2 (proj2 Hsteps)) |].
                             apply (IH rest3 byte1 byte2 byte3
                                      ltac:(cbn in Hlength; lia) Hrest3 Hctx').
                             exact Hr.
Qed.

(**
  [utf8_rodata_tables_rfc3629_equiv] proves that for every byte stream [bytes] of
  arbitrary length, the exact RODATA tables from [wire/asm_utf8_amd64.s] and
  [wire/asm_utf8_arm64.s] accept [bytes] if and only if [bytes] is valid RFC 3629
  UTF-8.

  Takes [bytes] ([list Z]) which holds bytes in [0, 256).
*)
Theorem utf8_rodata_tables_rfc3629_equiv : forall (bytes : list Z),
  Forall (fun byte_val => 0 <= byte_val < 256) bytes ->
  (kl_valid_stream bytes = true <-> rfc3629_valid bytes).
Proof.
  intros bytes Hbytes.
  unfold kl_valid_stream.
  apply (kl_stream_aux_iff_rfc3629 (List.length bytes) bytes 0 0 0).
  - lia.
  - exact Hbytes.
  - unfold clean_ctx.
    lia.
Qed.

(**
  [utf8_rejects_overlong_2byte] proves [0xC0..0xC1] 2-byte overlongs are rejected by the
  RODATA tables.

  Takes [byte0] ([Z]) which is [0xC0] or [0xC1].
  Takes [byte1] ([Z]) which is any byte in [0, 256).
*)
Corollary utf8_rejects_overlong_2byte : forall byte0 byte1,
  192 <= byte0 <= 193 ->
  0 <= byte1 < 256 ->
  kl_valid_stream [byte0; byte1] = false.
Proof.
  intros byte0 byte1 Hbyte0 Hbyte1.
  destruct (kl_valid_stream [byte0; byte1]) eqn:Heq; [| reflexivity].
  apply utf8_rodata_tables_rfc3629_equiv in Heq.
  - inversion Heq as [|? ? Hr1 _ |? ? ? Hr2 _ | |]; subst.
    + unfold rfc3629_1byte in Hr1.
      lia.
    + destruct Hr2 as [Hr2a _].
      lia.
  - constructor; [lia | constructor; [lia | constructor]].
Qed.

(**
  [utf8_rejects_surrogates] proves all UTF-16 surrogates ([U+D800..U+DFFF], bytes [ED
  A0..BF 80..BF]) are rejected by the RODATA tables.

  Takes [byte1] ([Z]) which is in [0xA0..0xBF].
  Takes [byte2] ([Z]) which is in [0x80..0xBF].
*)
Corollary utf8_rejects_surrogates : forall byte1 byte2,
  160 <= byte1 <= 191 ->
  128 <= byte2 <= 191 ->
  kl_valid_stream [237; byte1; byte2] = false.
Proof.
  intros byte1 byte2 Hbyte1 Hbyte2.
  destruct (kl_valid_stream [237; byte1; byte2]) eqn:Heq; [| reflexivity].
  apply utf8_rodata_tables_rfc3629_equiv in Heq.
  - inversion Heq as [|? ? Hr1 _ |? ? ? Hr2 _ |? ? ? ? Hr3 _ |]; subst.
    + unfold rfc3629_1byte in Hr1.
      lia.
    + destruct Hr2 as [Hr2a _].
      lia.
    + destruct Hr3 as [[[Ha Hb] | [[Ha Hb] | [[Ha Hb] | [Ha Hb]]]] _];
        unfold is_cont in *; lia.
  - constructor; [lia | constructor; [lia | constructor; [lia | constructor]]].
Qed.

(**
  [utf8_rejects_above_max_unicode] proves code points above [U+10FFFF] ([F4 90..BF ..]
  and [F5..FF ..]) are rejected by the RODATA tables.

  Takes [byte0] ([Z]) which is in [0xF4..0xFF].
  Takes [byte1] ([Z]) which is in [0, 256) with [byte0 = 0xF4 -> byte1 >= 0x90].
  Takes [byte2] ([Z]) which is in [0, 256).
  Takes [byte3] ([Z]) which is in [0, 256).
*)
Corollary utf8_rejects_above_max_unicode : forall byte0 byte1 byte2 byte3,
  ((byte0 = 244 /\ 144 <= byte1 < 256) \/
   (245 <= byte0 < 256 /\ 0 <= byte1 < 256)) ->
  0 <= byte2 < 256 ->
  0 <= byte3 < 256 ->
  kl_valid_stream [byte0; byte1; byte2; byte3] = false.
Proof.
  intros byte0 byte1 byte2 byte3 Hbyte01 Hbyte2 Hbyte3.
  destruct (kl_valid_stream [byte0; byte1; byte2; byte3]) eqn:Heq;
    [| reflexivity].
  apply utf8_rodata_tables_rfc3629_equiv in Heq.
  - inversion Heq as
      [|? ? Hr1 _ |? ? ? Hr2 _ |? ? ? ? Hr3 _ |? ? ? ? ? Hr4 _]; subst.
    + unfold rfc3629_1byte in Hr1.
      lia.
    + destruct Hr2 as [Hr2a _].
      lia.
    + apply rfc3629_3byte_bounds in Hr3.
      lia.
    + destruct Hr4 as [[[Ha Hb] | [[Ha Hb] | [Ha Hb]]] _];
        unfold is_cont in *; lia.
  - constructor; [lia |].
    constructor; [lia |].
    constructor; [lia |].
    constructor; [lia | constructor].
Qed.

(**
  [utf8_rejects_truncated_lead] proves a lone multi-byte lead byte ([>= 0xC0]) at
  end-of-stream is rejected by [utf8Incomplete32<>].

  Takes [byte0] ([Z]) which is in [0xC0..0xFF].
*)
Corollary utf8_rejects_truncated_lead : forall byte0,
  192 <= byte0 < 256 ->
  kl_valid_stream [byte0] = false.
Proof.
  intros byte0 Hbyte0.
  destruct (kl_valid_stream [byte0]) eqn:Heq; [| reflexivity].
  apply utf8_rodata_tables_rfc3629_equiv in Heq.
  - inversion Heq as [|? ? Hr1 _ | | |]; subst.
    unfold rfc3629_1byte in Hr1.
    lia.
  - constructor; [lia | constructor].
Qed.
