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

From Stdlib Require Import ZArith List Bool Lia.
From Proofs.spec Require Import PwkSchema.
Import ListNotations.
Open Scope Z_scope.

(**
  [wire_header_size] is the byte width of a full v1 frame header.
*)
Definition wire_header_size : Z := 48.

(**
  [wire_short_header_size] is the byte width of a compact v1 frame header.
*)
Definition wire_short_header_size : Z := 24.

(**
  [wire_section_desc_size] is the byte width of one directory descriptor.
*)
Definition wire_section_desc_size : Z := 16.

(**
  [wire_max_bytes_v1] is the maximum wire frame length in bytes (0x7FFFFFF8).
*)
Definition wire_max_bytes_v1 : Z := 2147483640.

(**
  [wire_block_words] counts 32-bit words in one 96-byte SIMD block.
*)
Definition wire_block_words : Z := 24.

(**
  [wire_max_grouped_checks] caps string fields and pad spans in a grouped string-only
  record verifier.
*)
Definition wire_max_grouped_checks : nat := 4%nat.

(**
  [wire_align_up_8] rounds [offset] up to the next multiple of eight bytes.

  Takes [offset] ([Z]) which is the byte offset to align.
*)
Definition wire_align_up_8 (offset : Z) : Z :=
  ((offset + 7) / 8) * 8.

(**
  [wire_align_up_8_ge] proves that [wire_align_up_8 offset] is at least [offset].

  Takes [offset] ([Z]) which is the byte offset to align.
*)
Lemma wire_align_up_8_ge : forall offset,
  offset <= wire_align_up_8 offset.
Proof.
  intro offset.
  unfold wire_align_up_8.
  pose proof (Z.div_mod (offset + 7) 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (offset + 7) 8 ltac:(lia)) as Hmod.
  lia.
Qed.

(**
  [wire_align_up_8_aligned] proves that [wire_align_up_8 offset] is divisible by
  [wire_record_align].

  Takes [offset] ([Z]) which is the byte offset to align.
*)
Lemma wire_align_up_8_aligned : forall offset,
  (wire_record_align | wire_align_up_8 offset).
Proof.
  intro offset.
  unfold wire_align_up_8, wire_record_align.
  exists ((offset + 7) / 8).
  reflexivity.
Qed.

(**
  [wire_string_record_spec] models one emitted [wire.StringRecordSpec] descriptor for a
  single-epoch record checked by [VerifyStringRecords1..4].
*)
Record wire_string_record_spec : Type := mk_wire_string_record_spec {
  (**
    [srs_section_id] is the wire section identifier of the record.
  *)
  srs_section_id   : Z;

  (**
    [srs_stride] is the fixed record stride in bytes.
  *)
  srs_stride       : Z;

  (**
    [srs_str_offsets] lists the byte offsets of all string fields in the record.
  *)
  srs_str_offsets  : list Z;

  (**
    [srs_pad_offsets] lists the starting byte offsets of padding gaps in the record.
  *)
  srs_pad_offsets  : list Z;

  (**
    [srs_pad_lengths] lists the lengths in bytes matching [srs_pad_offsets].
  *)
  srs_pad_lengths  : list Z;

  (**
    [srs_bounded_mask] is the bitmask of 32-bit words whose values are range-checked.
  *)
  srs_bounded_mask : Z;

  (**
    [srs_padding_mask] is the bitmask of 32-bit words covered by padding bytes.
  *)
  srs_padding_mask : Z
}.

(**
  [word_range_mask_aux] sets [remaining_words] consecutive word bits starting at
  [word_index].

  Takes [remaining_words] ([nat]) which bounds the word count.
  Takes [word_index] ([Z]) which is the starting 32-bit word index.
*)
Fixpoint word_range_mask_aux (remaining_words : nat) (word_index : Z) : Z :=
  match remaining_words with
  | O => 0
  | S count =>
      Z.lor (Z.shiftl 1 word_index) (word_range_mask_aux count (word_index + 1))
  end.

(**
  [str_base_mask] computes the single-record 32-bit word bitmask for all 4-byte aligned
  string reference offsets.

  Takes [offsets] ([list Z]) which lists string field byte offsets.
*)
Fixpoint str_base_mask (offsets : list Z) : Z :=
  match offsets with
  | [] => 0
  | offset :: rest => Z.lor (Z.shiftl 1 (offset / 4)) (str_base_mask rest)
  end.

(**
  [pad_base_mask] computes the single-record 32-bit word bitmask for whole 4-byte
  aligned padding spans.

  Takes [offsets] ([list Z]) which lists padding byte offsets.
  Takes [lengths] ([list Z]) which lists matching padding byte lengths.
*)
Fixpoint pad_base_mask (offsets lengths : list Z) : Z :=
  match offsets, lengths with
  | offset :: rest_offsets, length :: rest_lengths =>
      let word_count := Z.to_nat (length / 4) in
      Z.lor (word_range_mask_aux word_count (offset / 4))
        (pad_base_mask rest_offsets rest_lengths)
  | _, _ => 0
  end.

(**
  [tile_mask_aux] repeats [base_mask] [repetitions] times with word stride [step_words].

  Takes [repetitions] ([nat]) which counts record copies in one 96-byte block.
  Takes [step_words] ([Z]) which is the record stride in 32-bit words.
  Takes [shift] ([Z]) which is the current bit shift.
  Takes [base_mask] ([Z]) which is the single-record word bitmask.
*)
Fixpoint tile_mask_aux (repetitions : nat) (step_words shift base_mask : Z) : Z :=
  match repetitions with
  | O => 0
  | S count =>
      Z.lor (Z.shiftl base_mask shift)
        (tile_mask_aux count step_words (shift + step_words) base_mask)
  end.

(**
  [all_pads_word_alignedb] checks that every padding span starts and ends on a 4-byte
  boundary.

  Takes [offsets] ([list Z]) which lists padding byte offsets.
  Takes [lengths] ([list Z]) which lists matching padding byte lengths.
*)
Fixpoint all_pads_word_alignedb (offsets lengths : list Z) : bool :=
  match offsets, lengths with
  | [], [] => true
  | offset :: rest_offsets, length :: rest_lengths =>
      dividesb 4 offset &&
      dividesb 4 length &&
      all_pads_word_alignedb rest_offsets rest_lengths
  | _, _ => false
  end.

(**
  [can_tile_blockb] reports whether [string_spec] qualifies for 96-byte SIMD block word
  masks.

  Takes [string_spec] ([wire_string_record_spec]) which is the record verifier
  specification.
*)
Definition can_tile_blockb (string_spec : wire_string_record_spec) : bool :=
  (0 <? srs_stride string_spec) &&
  dividesb 4 (srs_stride string_spec) &&
  dividesb (srs_stride string_spec) wire_record_block_size &&
  forallb (dividesb 4) (srs_str_offsets string_spec) &&
  all_pads_word_alignedb (srs_pad_offsets string_spec) (srs_pad_lengths string_spec).

(**
  [expected_bounded_mask] computes the canonical 24-bit SIMD string-reference word mask
  for [string_spec], or zero when it does not tile a 96-byte block.

  Takes [string_spec] ([wire_string_record_spec]) which is the record verifier
  specification.
*)
Definition expected_bounded_mask (string_spec : wire_string_record_spec) : Z :=
  if can_tile_blockb string_spec then
    let repetitions := Z.to_nat (wire_record_block_size / srs_stride string_spec) in
    let step_words := srs_stride string_spec / 4 in
    tile_mask_aux repetitions step_words 0 (str_base_mask (srs_str_offsets string_spec))
  else
    0.

(**
  [expected_padding_mask] computes the canonical 24-bit SIMD padding word mask for
  [string_spec], or zero when it does not tile a 96-byte block.

  Takes [string_spec] ([wire_string_record_spec]) which is the record verifier
  specification.
*)
Definition expected_padding_mask (string_spec : wire_string_record_spec) : Z :=
  if can_tile_blockb string_spec then
    let repetitions := Z.to_nat (wire_record_block_size / srs_stride string_spec) in
    let step_words := srs_stride string_spec / 4 in
    tile_mask_aux repetitions step_words 0
      (pad_base_mask (srs_pad_offsets string_spec) (srs_pad_lengths string_spec))
  else
    0.

(**
  [str_offsets_disjoint] states that every pair of distinct string reference offsets
  occupies disjoint 4-byte ranges.

  Takes [offsets] ([list Z]) which lists string field byte offsets.
*)
Fixpoint str_offsets_disjoint (offsets : list Z) : Prop :=
  match offsets with
  | [] => True
  | head_offset :: rest_offsets =>
      Forall
        (fun other_offset =>
          ranges_disjoint head_offset wire_ref_size other_offset wire_ref_size)
        rest_offsets /\
      str_offsets_disjoint rest_offsets
  end.

(**
  [str_offsets_disjointb] decides [str_offsets_disjoint].

  Takes [offsets] ([list Z]) which lists string field byte offsets.
*)
Fixpoint str_offsets_disjointb (offsets : list Z) : bool :=
  match offsets with
  | [] => true
  | head_offset :: rest_offsets =>
      forallb
        (fun other_offset =>
          ranges_disjointb head_offset wire_ref_size other_offset wire_ref_size)
        rest_offsets &&
      str_offsets_disjointb rest_offsets
  end.

(**
  [str_offsets_disjointb_sound] proves [str_offsets_disjointb] sound.

  Takes [offsets] ([list Z]) which lists string field byte offsets.
*)
Lemma str_offsets_disjointb_sound : forall offsets,
  str_offsets_disjointb offsets = true -> str_offsets_disjoint offsets.
Proof.
  induction offsets as [| head_offset rest_offsets IH].
  - intro Hdisj.
    exact I.
  - intro Hdisj.
    simpl in Hdisj.
    apply Bool.andb_true_iff in Hdisj.
    destruct Hdisj as [Hhead Htail].
    simpl.
    split.
    + apply Forall_forall.
      intros other_offset Hin.
      rewrite forallb_forall in Hhead.
      apply ranges_disjointb_sound.
      exact (Hhead other_offset Hin).
    + apply IH.
      exact Htail.
Qed.

(**
  [pads_within_stride] states that every padding span [(pad_offset, pad_length)] lies
  within [[0, stride)] with positive length and does not overlap any string reference
  offset.

  Takes [stride] ([Z]) which is the epoch-0 record stride in bytes.
  Takes [string_offsets] ([list Z]) which lists string field byte offsets.
  Takes [pad_offsets] ([list Z]) which lists padding byte offsets.
  Takes [pad_lengths] ([list Z]) which lists matching padding byte lengths.
*)
Fixpoint pads_within_stride (stride : Z)
    (string_offsets pad_offsets pad_lengths : list Z) : Prop :=
  match pad_offsets, pad_lengths with
  | [], [] => True
  | pad_offset :: rest_offsets, pad_length :: rest_lengths =>
      0 <= pad_offset /\
      0 < pad_length /\
      pad_offset + pad_length <= stride /\
      Forall
        (fun string_offset =>
          ranges_disjoint pad_offset pad_length string_offset wire_ref_size)
        string_offsets /\
      pads_within_stride stride string_offsets rest_offsets rest_lengths
  | _, _ => False
  end.

(**
  [pads_within_strideb] decides [pads_within_stride].

  Takes [stride] ([Z]) which is the epoch-0 record stride in bytes.
  Takes [string_offsets] ([list Z]) which lists string field byte offsets.
  Takes [pad_offsets] ([list Z]) which lists padding byte offsets.
  Takes [pad_lengths] ([list Z]) which lists matching padding byte lengths.
*)
Fixpoint pads_within_strideb (stride : Z)
    (string_offsets pad_offsets pad_lengths : list Z) : bool :=
  match pad_offsets, pad_lengths with
  | [], [] => true
  | pad_offset :: rest_offsets, pad_length :: rest_lengths =>
      (0 <=? pad_offset) &&
      (0 <? pad_length) &&
      (pad_offset + pad_length <=? stride) &&
      forallb
        (fun string_offset =>
          ranges_disjointb pad_offset pad_length string_offset wire_ref_size)
        string_offsets &&
      pads_within_strideb stride string_offsets rest_offsets rest_lengths
  | _, _ => false
  end.

(**
  [pads_within_strideb_sound] proves [pads_within_strideb] sound.

  Takes [stride] ([Z]) which is the epoch-0 record stride in bytes.
  Takes [string_offsets] ([list Z]) which lists string field byte offsets.
  Takes [pad_offsets] ([list Z]) which lists padding byte offsets.
  Takes [pad_lengths] ([list Z]) which lists matching padding byte lengths.
*)
Lemma pads_within_strideb_sound : forall stride string_offsets pad_offsets pad_lengths,
  pads_within_strideb stride string_offsets pad_offsets pad_lengths = true ->
  pads_within_stride stride string_offsets pad_offsets pad_lengths.
Proof.
  intros stride string_offsets pad_offsets.
  induction pad_offsets as [| pad_offset rest_offsets IH]; intros pad_lengths Hwell_formed.
  - destruct pad_lengths as [| pad_length rest_lengths].
    + exact I.
    + discriminate.
  - destruct pad_lengths as [| pad_length rest_lengths].
    + discriminate.
    + simpl in Hwell_formed.
      repeat rewrite Bool.andb_true_iff in Hwell_formed.
      destruct Hwell_formed as [[[[Hlow Hpos] Hhigh] Hdisj] Hrest].
      simpl.
      repeat split.
      * apply Z.leb_le.
        exact Hlow.
      * apply Z.ltb_lt.
        exact Hpos.
      * apply Z.leb_le.
        exact Hhigh.
      * apply Forall_forall.
        intros string_offset Hin.
        rewrite forallb_forall in Hdisj.
        apply ranges_disjointb_sound.
        exact (Hdisj string_offset Hin).
      * apply IH.
        exact Hrest.
Qed.

(**
  [string_record_spec_valid] states the complete propositional invariant for one
  [wire.StringRecordSpec] descriptor.

  Takes [string_spec] ([wire_string_record_spec]) which is the descriptor to check.
*)
Definition string_record_spec_valid (string_spec : wire_string_record_spec) : Prop :=
  wire_id_first_schema <= srs_section_id string_spec /\
  srs_section_id string_spec < wire_id_reserved_max /\
  0 < srs_stride string_spec /\
  (wire_record_align | srs_stride string_spec) /\
  (1 <= length (srs_str_offsets string_spec) <= wire_max_grouped_checks)%nat /\
  (length (srs_pad_offsets string_spec) <= wire_max_grouped_checks)%nat /\
  Forall
    (fun offset =>
      0 <= offset /\ offset + wire_ref_size <= srs_stride string_spec /\ (4 | offset))
    (srs_str_offsets string_spec) /\
  str_offsets_disjoint (srs_str_offsets string_spec) /\
  pads_within_stride (srs_stride string_spec) (srs_str_offsets string_spec)
    (srs_pad_offsets string_spec) (srs_pad_lengths string_spec) /\
  srs_bounded_mask string_spec = expected_bounded_mask string_spec /\
  srs_padding_mask string_spec = expected_padding_mask string_spec /\
  Z.land (srs_bounded_mask string_spec) (srs_padding_mask string_spec) = 0.

(**
  [wf_string_record_spec] decides [string_record_spec_valid].

  Takes [string_spec] ([wire_string_record_spec]) which is the descriptor to check.
*)
Definition wf_string_record_spec (string_spec : wire_string_record_spec) : bool :=
  (wire_id_first_schema <=? srs_section_id string_spec) &&
  (srs_section_id string_spec <? wire_id_reserved_max) &&
  (0 <? srs_stride string_spec) &&
  dividesb wire_record_align (srs_stride string_spec) &&
  (1 <=? length (srs_str_offsets string_spec))%nat &&
  (length (srs_str_offsets string_spec) <=? wire_max_grouped_checks)%nat &&
  (length (srs_pad_offsets string_spec) <=? wire_max_grouped_checks)%nat &&
  forallb
    (fun offset =>
      (0 <=? offset) &&
      (offset + wire_ref_size <=? srs_stride string_spec) &&
      dividesb 4 offset)
    (srs_str_offsets string_spec) &&
  str_offsets_disjointb (srs_str_offsets string_spec) &&
  pads_within_strideb (srs_stride string_spec) (srs_str_offsets string_spec)
    (srs_pad_offsets string_spec) (srs_pad_lengths string_spec) &&
  (srs_bounded_mask string_spec =? expected_bounded_mask string_spec) &&
  (srs_padding_mask string_spec =? expected_padding_mask string_spec) &&
  (Z.land (srs_bounded_mask string_spec) (srs_padding_mask string_spec) =? 0).

(**
  [wf_string_record_spec_sound] proves [wf_string_record_spec] sound for
  [string_record_spec_valid] with zero axioms.

  Takes [string_spec] ([wire_string_record_spec]) which is the descriptor to check.
*)
Theorem wf_string_record_spec_sound : forall string_spec,
  wf_string_record_spec string_spec = true ->
  string_record_spec_valid string_spec.
Proof.
  intros string_spec Hwell_formed.
  unfold wf_string_record_spec in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as
    [[[[[[[[[[[[Hid_low Hid_high] Hstride_pos] Hstride_div] Hstr_min] Hstr_max] Hpad_max]
      Hstr_offs] Hstr_disj] Hpads] Hbounded] Hpadding] Hmasks_disj].
  unfold string_record_spec_valid.
  repeat split.
  - apply Z.leb_le.
    exact Hid_low.
  - apply Z.ltb_lt.
    exact Hid_high.
  - apply Z.ltb_lt.
    exact Hstride_pos.
  - exact (proj2 (dividesb_sound _ _ Hstride_div)).
  - apply Nat.leb_le.
    exact Hstr_min.
  - apply Nat.leb_le.
    exact Hstr_max.
  - apply Nat.leb_le.
    exact Hpad_max.
  - apply Forall_forall.
    intros offset Hin.
    rewrite forallb_forall in Hstr_offs.
    specialize (Hstr_offs offset Hin).
    repeat rewrite Bool.andb_true_iff in Hstr_offs.
    destruct Hstr_offs as [[Hlow Hhigh] Hdiv].
    repeat split.
    + apply Z.leb_le.
      exact Hlow.
    + apply Z.leb_le.
      exact Hhigh.
    + exact (proj2 (dividesb_sound _ _ Hdiv)).
  - apply str_offsets_disjointb_sound.
    exact Hstr_disj.
  - apply pads_within_strideb_sound.
    exact Hpads.
  - apply Z.eqb_eq.
    exact Hbounded.
  - apply Z.eqb_eq.
    exact Hpadding.
  - apply Z.eqb_eq.
    exact Hmasks_disj.
Qed.
