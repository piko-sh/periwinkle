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

From Stdlib Require Import ZArith String List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

(**
  [wire_record_align] is the mandatory byte alignment of every record epoch stride.
*)
Definition wire_record_align : Z := 8.

(**
  [wire_ref_size] is the byte width of a 32-bit slab or record reference.
*)
Definition wire_ref_size : Z := 4.

(**
  [wire_slice_size] is the byte width of a (start, count) slice reference.
*)
Definition wire_slice_size : Z := 8.

(**
  [wire_union_size] is the byte width of an inline tagged union slot.
*)
Definition wire_union_size : Z := 8.

(**
  [wire_section_kind_record] identifies a fixed-stride record table section.
*)
Definition wire_section_kind_record : Z := 1.

(**
  [wire_section_kind_string] identifies the deduplicated UTF-8 string slab.
*)
Definition wire_section_kind_string : Z := 2.

(**
  [wire_section_kind_blob] identifies the sequential owned binary blob slab.
*)
Definition wire_section_kind_blob : Z := 3.

(**
  [wire_section_kind_vector] identifies a fixed-width element vector section.
*)
Definition wire_section_kind_vector : Z := 4.

(**
  [wire_id_string_slab] is the reserved section identifier for StringSlab.
*)
Definition wire_id_string_slab : Z := 0.

(**
  [wire_id_blob_slab] is the reserved section identifier for BlobSlab.
*)
Definition wire_id_blob_slab : Z := 1.

(**
  [wire_id_first_schema] is the first section identifier assignable to schema sections.
*)
Definition wire_id_first_schema : Z := 2.

(**
  [wire_id_reserved_max] is the upper sentinel section identifier.
*)
Definition wire_id_reserved_max : Z := 65535.

(**
  [wire_max_presence_bits] caps the number of presence bits per epoch.
*)
Definition wire_max_presence_bits : Z := 64.

(**
  [wire_record_block_size] is the byte width of one SIMD verification block.
*)
Definition wire_record_block_size : Z := 96.

(**
  [pwk_field_kind] classifies the wire representation of a schema field.
*)
Inductive pwk_field_kind : Type :=
  (**
    [FKBool] represents a 1-byte Boolean field.
  *)
  | FKBool

  (**
    [FKU8] represents an unsigned 8-bit integer field.
  *)
  | FKU8

  (**
    [FKI8] represents a signed 8-bit integer field.
  *)
  | FKI8

  (**
    [FKU16] represents an unsigned 16-bit integer field.
  *)
  | FKU16

  (**
    [FKI16] represents a signed 16-bit integer field.
  *)
  | FKI16

  (**
    [FKU32] represents an unsigned 32-bit integer field.
  *)
  | FKU32

  (**
    [FKI32] represents a signed 32-bit integer field.
  *)
  | FKI32

  (**
    [FKU64] represents an unsigned 64-bit integer field.
  *)
  | FKU64

  (**
    [FKI64] represents a signed 64-bit integer field.
  *)
  | FKI64

  (**
    [FKF32] represents a 32-bit IEEE 754 floating-point field.
  *)
  | FKF32

  (**
    [FKF64] represents a 64-bit IEEE 754 floating-point field.
  *)
  | FKF64

  (**
    [FKString] represents a UTF-8 string reference field pointing into the string table.
  *)
  | FKString

  (**
    [FKBytes] represents a raw byte-slice reference field pointing into the blob slab.
  *)
  | FKBytes

  (**
    [FKEnum] represents a named enumeration field.
  *)
  | FKEnum

  (**
    [FKStruct] represents an inline value-struct field.
  *)
  | FKStruct

  (**
    [FKUnion] represents a tagged union field.
  *)
  | FKUnion

  (**
    [FKRecord] represents a typed reference to another record table.
  *)
  | FKRecord

  (**
    [FKArray] represents a fixed-length inline array field.
  *)
  | FKArray

  (**
    [FKSlice] represents a variable-length slice reference field.
  *)
  | FKSlice

  (**
    [FKMap] represents a key-sorted map reference field.
  *)
  | FKMap

  (**
    [FKValue] represents a dynamic value reference field pointing into the value node table.
  *)
  | FKValue.

(**
  [pwk_graph_kind] classifies the ownership and traversal kind of a record.
*)
Inductive pwk_graph_kind : Type :=
  (**
    [GKOwned] marks a record table with unique parent ownership.
  *)
  | GKOwned

  (**
    [GKTree] marks a record table forming a verified breadth-first tree.
  *)
  | GKTree

  (**
    [GKDAG] marks a record table forming a verified directed acyclic graph.
  *)
  | GKDAG

  (**
    [GKShared] marks a record table that may be referenced from multiple owners.
  *)
  | GKShared.

(**
  [pwk_pad] records one interior or trailing zero-padding span in a record.
*)
Record pwk_pad : Type := mk_pwk_pad {
  (**
    [pp_offset] is the starting byte offset of the padding span within the record.
  *)
  pp_offset : Z;

  (**
    [pp_length] is the length of the padding span in bytes.
  *)
  pp_length : Z
}.

(**
  [pwk_field] describes the placed wire layout of one record field.
*)
Record pwk_field : Type := mk_pwk_field {
  (**
    [pf_name] is the schema name of the field.
  *)
  pf_name           : string;

  (**
    [pf_kind] is the wire representation kind of the field.
  *)
  pf_kind           : pwk_field_kind;

  (**
    [pf_offset] is the starting byte offset of the field within the record.
  *)
  pf_offset         : Z;

  (**
    [pf_size] is the inline byte width of the field.
  *)
  pf_size           : Z;

  (**
    [pf_align] is the required byte alignment of the field.
  *)
  pf_align          : Z;

  (**
    [pf_epoch] is the zero-based evolution epoch in which the field was introduced.
  *)
  pf_epoch          : Z;

  (**
    [pf_epoch_end] is the exclusive ending byte offset of the field's epoch.
  *)
  pf_epoch_end      : Z;

  (**
    [pf_has_bitmask] reports whether the field uses an optional presence bitmask bit.
  *)
  pf_has_bitmask    : bool;

  (**
    [pf_bitmask_offset] is the byte offset of the presence bitmask word when present.
  *)
  pf_bitmask_offset : Z;

  (**
    [pf_bitmask_size] is the width in bytes of the presence bitmask word.
  *)
  pf_bitmask_size   : Z;

  (**
    [pf_bitmask_bit] is the bit index within the presence bitmask word.
  *)
  pf_bitmask_bit    : Z;

  (**
    [pf_target_slot] is the target section slot for reference fields, or [-1] if none.
  *)
  pf_target_slot    : Z;

  (**
    [pf_deprecated] reports whether the field is marked deprecated in the schema.
  *)
  pf_deprecated     : bool
}.

(**
  [pwk_epoch] describes one evolution epoch of a record table.
*)
Record pwk_epoch : Type := mk_pwk_epoch {
  (**
    [pe_index] is the zero-based epoch index.
  *)
  pe_index          : Z;

  (**
    [pe_start] is the inclusive starting byte offset of the epoch.
  *)
  pe_start          : Z;

  (**
    [pe_end] is the exclusive ending byte offset of the epoch.
  *)
  pe_end            : Z;

  (**
    [pe_bitmask_offset] is the starting byte offset of the epoch's presence bitmask.
  *)
  pe_bitmask_offset : Z;

  (**
    [pe_bitmask_size] is the byte width of the epoch's presence bitmask.
  *)
  pe_bitmask_size   : Z;

  (**
    [pe_bitmask_bits] is the number of active presence bits used in the epoch.
  *)
  pe_bitmask_bits   : Z;

  (**
    [pe_pads] lists all zero-padding spans inside the epoch.
  *)
  pe_pads           : list pwk_pad
}.

(**
  [pwk_record] describes one record table in a schema.
*)
Record pwk_record : Type := mk_pwk_record {
  (**
    [pr_name] is the schema name of the record type.
  *)
  pr_name          : string;

  (**
    [pr_slot] is the directory slot index assigned to the record table.
  *)
  pr_slot          : Z;

  (**
    [pr_section_id] is the stable wire section identifier of the record table.
  *)
  pr_section_id    : Z;

  (**
    [pr_graph_kind] classifies the ownership and graph structure of the record.
  *)
  pr_graph_kind    : pwk_graph_kind;

  (**
    [pr_is_root] reports whether this record table is the schema root.
  *)
  pr_is_root       : bool;

  (**
    [pr_epoch0_stride] is the byte stride of epoch 0 records.
  *)
  pr_epoch0_stride : Z;

  (**
    [pr_latest_stride] is the byte stride of the latest evolution epoch.
  *)
  pr_latest_stride : Z;

  (**
    [pr_epochs] lists all evolution epochs of the record in order.
  *)
  pr_epochs        : list pwk_epoch;

  (**
    [pr_fields] lists all placed fields of the record.
  *)
  pr_fields        : list pwk_field
}.

(**
  [pwk_section] describes one section directory slot of a schema.
*)
Record pwk_section : Type := mk_pwk_section {
  (**
    [psec_slot] is the zero-based directory slot index.
  *)
  psec_slot    : Z;

  (**
    [psec_id] is the stable wire section identifier.
  *)
  psec_id      : Z;

  (**
    [psec_kind] is the numeric wire section kind code.
  *)
  psec_kind    : Z;

  (**
    [psec_stride] is the primary byte stride of elements in this section.
  *)
  psec_stride  : Z;

  (**
    [psec_strides] lists all valid epoch strides accepted for this section.
  *)
  psec_strides : list Z
}.

(**
  [pwk_schema] bundles all sections and record layouts of a schema.
*)
Record pwk_schema : Type := mk_pwk_schema {
  (**
    [ps_name] is the schema package name.
  *)
  ps_name        : string;

  (**
    [ps_slot_count] is the total number of directory slots in the schema.
  *)
  ps_slot_count  : Z;

  (**
    [ps_string_slot] is the directory slot of the string table, or [-1] if absent.
  *)
  ps_string_slot : Z;

  (**
    [ps_blob_slot] is the directory slot of the blob slab, or [-1] if absent.
  *)
  ps_blob_slot   : Z;

  (**
    [ps_sections] lists every section directory specification in slot order.
  *)
  ps_sections    : list pwk_section;

  (**
    [ps_records] lists every record layout specification in the schema.
  *)
  ps_records     : list pwk_record
}.

(**
  [valid_align] states that an alignment value is 1, 2, 4, or 8 bytes.

  Takes [alignment] ([Z]) which is the byte alignment to check.
*)
Definition valid_align (alignment : Z) : Prop :=
  alignment = 1 \/ alignment = 2 \/ alignment = 4 \/ alignment = 8.

(**
  [valid_alignb] decides [valid_align].

  Takes [alignment] ([Z]) which is the byte alignment to check.
*)
Definition valid_alignb (alignment : Z) : bool :=
  (alignment =? 1) || (alignment =? 2) || (alignment =? 4) || (alignment =? 8).

(**
  [valid_alignb_sound] proves [valid_alignb] sound for [valid_align].

  Takes [alignment] ([Z]) which is the byte alignment being checked.
*)
Lemma valid_alignb_sound : forall alignment,
  valid_alignb alignment = true -> valid_align alignment.
Proof.
  intros alignment Hvalid.
  unfold valid_alignb in Hvalid.
  repeat rewrite Bool.orb_true_iff in Hvalid.
  repeat rewrite Z.eqb_eq in Hvalid.
  unfold valid_align.
  lia.
Qed.

(**
  [valid_bitmask_size] states that a presence bitmask width is 1, 2, 4, or 8 bytes.

  Takes [mask_size] ([Z]) which is the bitmask width in bytes.
*)
Definition valid_bitmask_size (mask_size : Z) : Prop :=
  mask_size = 1 \/ mask_size = 2 \/ mask_size = 4 \/ mask_size = 8.

(**
  [valid_bitmask_sizeb] decides [valid_bitmask_size].

  Takes [mask_size] ([Z]) which is the bitmask width in bytes.
*)
Definition valid_bitmask_sizeb (mask_size : Z) : bool :=
  valid_alignb mask_size.

(**
  [valid_bitmask_sizeb_sound] proves [valid_bitmask_sizeb] sound.

  Takes [mask_size] ([Z]) which is the bitmask width in bytes.
*)
Lemma valid_bitmask_sizeb_sound : forall mask_size,
  valid_bitmask_sizeb mask_size = true -> valid_bitmask_size mask_size.
Proof.
  intros mask_size Hvalid.
  exact (valid_alignb_sound mask_size Hvalid).
Qed.

(**
  [dividesb] checks whether [divisor] divides [dividend] when [0 < divisor].

  Takes [divisor] ([Z]) which is the divisor.
  Takes [dividend] ([Z]) which is the dividend.
*)
Definition dividesb (divisor dividend : Z) : bool :=
  (0 <? divisor) && ((dividend mod divisor) =? 0).

(**
  [dividesb_sound] proves that [dividesb divisor dividend = true] implies [0 < divisor]
  and [(divisor | dividend)].

  Takes [divisor] ([Z]) which is the divisor.
  Takes [dividend] ([Z]) which is the dividend.
*)
Lemma dividesb_sound : forall divisor dividend,
  dividesb divisor dividend = true -> 0 < divisor /\ (divisor | dividend).
Proof.
  intros divisor dividend Hdiv.
  unfold dividesb in Hdiv.
  apply Bool.andb_true_iff in Hdiv.
  destruct Hdiv as [Hpos Hmod].
  apply Z.ltb_lt in Hpos.
  apply Z.eqb_eq in Hmod.
  split.
  - exact Hpos.
  - exists (dividend / divisor).
    pose proof (Z.div_mod dividend divisor ltac:(lia)) as Hdm.
    lia.
Qed.

(**
  [ranges_disjoint] states that byte intervals [[first_offset, first_offset +
  first_size)] and [[second_offset, second_offset + second_size)] do not overlap.

  Takes [first_offset] ([Z]) which is the first interval start offset.
  Takes [first_size] ([Z]) which is the first interval byte width.
  Takes [second_offset] ([Z]) which is the second interval start offset.
  Takes [second_size] ([Z]) which is the second interval byte width.
*)
Definition ranges_disjoint (first_offset first_size second_offset second_size : Z) : Prop :=
  first_offset + first_size <= second_offset \/
  second_offset + second_size <= first_offset.

(**
  [ranges_disjointb] decides [ranges_disjoint].

  Takes [first_offset] ([Z]) which is the first interval start offset.
  Takes [first_size] ([Z]) which is the first interval byte width.
  Takes [second_offset] ([Z]) which is the second interval start offset.
  Takes [second_size] ([Z]) which is the second interval byte width.
*)
Definition ranges_disjointb (first_offset first_size second_offset second_size : Z) : bool :=
  (first_offset + first_size <=? second_offset) ||
  (second_offset + second_size <=? first_offset).

(**
  [ranges_disjointb_sound] proves [ranges_disjointb] sound.

  Takes [first_offset] ([Z]) which is the first interval start offset.
  Takes [first_size] ([Z]) which is the first interval byte width.
  Takes [second_offset] ([Z]) which is the second interval start offset.
  Takes [second_size] ([Z]) which is the second interval byte width.
*)
Lemma ranges_disjointb_sound :
  forall first_offset first_size second_offset second_size,
    ranges_disjointb first_offset first_size second_offset second_size = true ->
    ranges_disjoint first_offset first_size second_offset second_size.
Proof.
  intros first_offset first_size second_offset second_size Hdisj.
  unfold ranges_disjointb in Hdisj.
  apply Bool.orb_true_iff in Hdisj.
  unfold ranges_disjoint.
  destruct Hdisj as [Hleft | Hright].
  - left.
    apply Z.leb_le.
    exact Hleft.
  - right.
    apply Z.leb_le.
    exact Hright.
Qed.

(**
  [field_layout_valid] states the alignment, bounds, target-slot, and presence-bitmask
  invariants of one record field.

  Takes [slot_count] ([Z]) which is the number of section slots in the schema.
  Takes [field] ([pwk_field]) which is the field specification.
*)
Definition field_layout_valid (slot_count : Z) (field : pwk_field) : Prop :=
  valid_align (pf_align field) /\
  0 < pf_size field /\
  0 <= pf_offset field /\
  (pf_align field | pf_offset field) /\
  0 <= pf_epoch field /\
  pf_offset field + pf_size field <= pf_epoch_end field /\
  (wire_record_align | pf_epoch_end field) /\
  (pf_target_slot field = -1 \/
    (0 <= pf_target_slot field /\ pf_target_slot field < slot_count)) /\
  (pf_has_bitmask field = true ->
    valid_bitmask_size (pf_bitmask_size field) /\
    0 <= pf_bitmask_offset field /\
    (pf_bitmask_size field | pf_bitmask_offset field) /\
    pf_bitmask_offset field + pf_bitmask_size field <= pf_epoch_end field /\
    0 <= pf_bitmask_bit field /\
    pf_bitmask_bit field < 8 * pf_bitmask_size field /\
    ranges_disjoint (pf_offset field) (pf_size field)
      (pf_bitmask_offset field) (pf_bitmask_size field)).

(**
  [wf_field] decides [field_layout_valid].

  Takes [slot_count] ([Z]) which is the number of section slots in the schema.
  Takes [field] ([pwk_field]) which is the field specification.
*)
Definition wf_field (slot_count : Z) (field : pwk_field) : bool :=
  valid_alignb (pf_align field) &&
  (0 <? pf_size field) &&
  (0 <=? pf_offset field) &&
  dividesb (pf_align field) (pf_offset field) &&
  (0 <=? pf_epoch field) &&
  (pf_offset field + pf_size field <=? pf_epoch_end field) &&
  dividesb wire_record_align (pf_epoch_end field) &&
  ((pf_target_slot field =? -1) ||
    ((0 <=? pf_target_slot field) && (pf_target_slot field <? slot_count))) &&
  if pf_has_bitmask field then
    valid_bitmask_sizeb (pf_bitmask_size field) &&
    (0 <=? pf_bitmask_offset field) &&
    dividesb (pf_bitmask_size field) (pf_bitmask_offset field) &&
    (pf_bitmask_offset field + pf_bitmask_size field <=? pf_epoch_end field) &&
    (0 <=? pf_bitmask_bit field) &&
    (pf_bitmask_bit field <? 8 * pf_bitmask_size field) &&
    ranges_disjointb (pf_offset field) (pf_size field)
      (pf_bitmask_offset field) (pf_bitmask_size field)
  else
    true.

(**
  [wf_field_sound] proves [wf_field] sound for [field_layout_valid].

  Takes [slot_count] ([Z]) which is the number of section slots in the schema.
  Takes [field] ([pwk_field]) which is the field specification.
*)
Lemma wf_field_sound : forall slot_count field,
  wf_field slot_count field = true -> field_layout_valid slot_count field.
Proof.
  intros slot_count field Hwell_formed.
  unfold wf_field in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as
    [[[[[[[[Halign Hsize] Hoffset] Hdiv] Hepoch] Hend] Halign8] Hslot] Hmask].
  unfold field_layout_valid.
  repeat match goal with |- _ /\ _ => split end.
  - apply valid_alignb_sound.
    exact Halign.
  - apply Z.ltb_lt.
    exact Hsize.
  - apply Z.leb_le.
    exact Hoffset.
  - exact (proj2 (dividesb_sound _ _ Hdiv)).
  - apply Z.leb_le.
    exact Hepoch.
  - apply Z.leb_le.
    exact Hend.
  - exact (proj2 (dividesb_sound _ _ Halign8)).
  - apply Bool.orb_true_iff in Hslot.
    destruct Hslot as [Hnone | Hrange].
    + left.
      apply Z.eqb_eq.
      exact Hnone.
    + right.
      apply Bool.andb_true_iff in Hrange.
      destruct Hrange as [Hlow Hhigh].
      split.
      * apply Z.leb_le.
        exact Hlow.
      * apply Z.ltb_lt.
        exact Hhigh.
  - intro Hhas_mask.
    rewrite Hhas_mask in Hmask.
    repeat rewrite Bool.andb_true_iff in Hmask.
    destruct Hmask as
      [[[[[[Hmask_size Hmask_off] Hmask_div] Hmask_end] Hbit_low] Hbit_high] Hdisj].
    repeat split.
    + apply valid_bitmask_sizeb_sound.
      exact Hmask_size.
    + apply Z.leb_le.
      exact Hmask_off.
    + exact (proj2 (dividesb_sound _ _ Hmask_div)).
    + apply Z.leb_le.
      exact Hmask_end.
    + apply Z.leb_le.
      exact Hbit_low.
    + apply Z.ltb_lt.
      exact Hbit_high.
    + apply ranges_disjointb_sound.
      exact Hdisj.
Qed.

(**
  [pairwise_disjoint] states that every pair of distinct fields in [fields] occupies
  disjoint byte ranges.

  Takes [fields] ([list pwk_field]) which is the list of placed fields.
*)
Fixpoint pairwise_disjoint (fields : list pwk_field) : Prop :=
  match fields with
  | [] => True
  | head_field :: tail_fields =>
      Forall (fun other_field =>
        ranges_disjoint (pf_offset head_field) (pf_size head_field)
          (pf_offset other_field) (pf_size other_field)) tail_fields /\
      pairwise_disjoint tail_fields
  end.

(**
  [pairwise_disjointb] decides [pairwise_disjoint].

  Takes [fields] ([list pwk_field]) which is the list of placed fields.
*)
Fixpoint pairwise_disjointb (fields : list pwk_field) : bool :=
  match fields with
  | [] => true
  | head_field :: tail_fields =>
      forallb (fun other_field =>
        ranges_disjointb (pf_offset head_field) (pf_size head_field)
          (pf_offset other_field) (pf_size other_field)) tail_fields &&
      pairwise_disjointb tail_fields
  end.

(**
  [pairwise_disjointb_sound] proves [pairwise_disjointb] sound.

  Takes [fields] ([list pwk_field]) which is the list of placed fields.
*)
Lemma pairwise_disjointb_sound : forall fields,
  pairwise_disjointb fields = true -> pairwise_disjoint fields.
Proof.
  induction fields as [| head_field tail_fields IH].
  - intro Hdisj.
    exact I.
  - intro Hdisj.
    simpl in Hdisj.
    apply Bool.andb_true_iff in Hdisj.
    destruct Hdisj as [Hhead Htail].
    simpl.
    split.
    + apply Forall_forall.
      intros other_field Hin.
      rewrite forallb_forall in Hhead.
      apply ranges_disjointb_sound.
      exact (Hhead other_field Hin).
    + apply IH.
      exact Htail.
Qed.

(**
  [pad_valid] states that a padding span lies inside [[start_offset, end_offset)] with
  positive length.

  Takes [start_offset] ([Z]) which is the inclusive epoch start offset.
  Takes [end_offset] ([Z]) which is the exclusive epoch end offset.
  Takes [pad] ([pwk_pad]) which is the padding span.
*)
Definition pad_valid (start_offset end_offset : Z) (pad : pwk_pad) : Prop :=
  start_offset <= pp_offset pad /\
  0 < pp_length pad /\
  pp_offset pad + pp_length pad <= end_offset.

(**
  [wf_pad] decides [pad_valid].

  Takes [start_offset] ([Z]) which is the inclusive epoch start offset.
  Takes [end_offset] ([Z]) which is the exclusive epoch end offset.
  Takes [pad] ([pwk_pad]) which is the padding span.
*)
Definition wf_pad (start_offset end_offset : Z) (pad : pwk_pad) : bool :=
  (start_offset <=? pp_offset pad) &&
  (0 <? pp_length pad) &&
  (pp_offset pad + pp_length pad <=? end_offset).

(**
  [wf_pad_sound] proves [wf_pad] sound for [pad_valid].

  Takes [start_offset] ([Z]) which is the inclusive epoch start offset.
  Takes [end_offset] ([Z]) which is the exclusive epoch end offset.
  Takes [pad] ([pwk_pad]) which is the padding span.
*)
Lemma wf_pad_sound : forall start_offset end_offset pad,
  wf_pad start_offset end_offset pad = true ->
  pad_valid start_offset end_offset pad.
Proof.
  intros start_offset end_offset pad Hwell_formed.
  unfold wf_pad in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as [[Hlow Hlength] Hhigh].
  unfold pad_valid.
  repeat split.
  - apply Z.leb_le.
    exact Hlow.
  - apply Z.ltb_lt.
    exact Hlength.
  - apply Z.leb_le.
    exact Hhigh.
Qed.

(**
  [epoch_valid] states the alignment, bitmask, and padding invariants of one record
  epoch.

  Takes [epoch] ([pwk_epoch]) which is the epoch specification.
*)
Definition epoch_valid (epoch : pwk_epoch) : Prop :=
  0 <= pe_index epoch /\
  0 <= pe_start epoch /\
  pe_start epoch <= pe_end epoch /\
  (wire_record_align | pe_start epoch) /\
  (wire_record_align | pe_end epoch) /\
  (pe_bitmask_size epoch <> 0 ->
    valid_bitmask_size (pe_bitmask_size epoch) /\
    pe_start epoch <= pe_bitmask_offset epoch /\
    (pe_bitmask_size epoch | pe_bitmask_offset epoch) /\
    pe_bitmask_offset epoch + pe_bitmask_size epoch <= pe_end epoch /\
    0 < pe_bitmask_bits epoch /\
    pe_bitmask_bits epoch <= 8 * pe_bitmask_size epoch) /\
  Forall (pad_valid (pe_start epoch) (pe_end epoch)) (pe_pads epoch).

(**
  [wf_epoch] decides [epoch_valid].

  Takes [epoch] ([pwk_epoch]) which is the epoch specification.
*)
Definition wf_epoch (epoch : pwk_epoch) : bool :=
  (0 <=? pe_index epoch) &&
  (0 <=? pe_start epoch) &&
  (pe_start epoch <=? pe_end epoch) &&
  dividesb wire_record_align (pe_start epoch) &&
  dividesb wire_record_align (pe_end epoch) &&
  (if pe_bitmask_size epoch =? 0 then
    true
   else
    valid_bitmask_sizeb (pe_bitmask_size epoch) &&
    (pe_start epoch <=? pe_bitmask_offset epoch) &&
    dividesb (pe_bitmask_size epoch) (pe_bitmask_offset epoch) &&
    (pe_bitmask_offset epoch + pe_bitmask_size epoch <=? pe_end epoch) &&
    (0 <? pe_bitmask_bits epoch) &&
    (pe_bitmask_bits epoch <=? 8 * pe_bitmask_size epoch)) &&
  forallb (wf_pad (pe_start epoch) (pe_end epoch)) (pe_pads epoch).

(**
  [wf_epoch_sound] proves [wf_epoch] sound for [epoch_valid].

  Takes [epoch] ([pwk_epoch]) which is the epoch specification.
*)
Lemma wf_epoch_sound : forall epoch,
  wf_epoch epoch = true -> epoch_valid epoch.
Proof.
  intros epoch Hwell_formed.
  unfold wf_epoch in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as [[[[[[Hindex Hstart] Horder] Hdiv_start] Hdiv_end] Hmask] Hpads].
  unfold epoch_valid.
  repeat match goal with |- _ /\ _ => split end.
  - apply Z.leb_le.
    exact Hindex.
  - apply Z.leb_le.
    exact Hstart.
  - apply Z.leb_le.
    exact Horder.
  - exact (proj2 (dividesb_sound _ _ Hdiv_start)).
  - exact (proj2 (dividesb_sound _ _ Hdiv_end)).
  - intro Hnonzero.
    destruct (Z.eqb_spec (pe_bitmask_size epoch) 0) as [Hzero | _].
    + contradiction.
    + repeat rewrite Bool.andb_true_iff in Hmask.
      destruct Hmask as [[[[[Hmask_size Hmask_low] Hmask_div] Hmask_high] Hbits_pos] Hbits_le].
      repeat split.
      * apply valid_bitmask_sizeb_sound.
        exact Hmask_size.
      * apply Z.leb_le.
        exact Hmask_low.
      * exact (proj2 (dividesb_sound _ _ Hmask_div)).
      * apply Z.leb_le.
        exact Hmask_high.
      * apply Z.ltb_lt.
        exact Hbits_pos.
      * apply Z.leb_le.
        exact Hbits_le.
  - apply Forall_forall.
    intros pad Hpad.
    rewrite forallb_forall in Hpads.
    apply wf_pad_sound.
    exact (Hpads pad Hpad).
Qed.

(**
  [strictly_ascending_Z] states that a list of integers is strictly increasing.

  Takes [values] ([list Z]) which is the sequence to check.
*)
Fixpoint strictly_ascending_Z (values : list Z) : Prop :=
  match values with
  | [] => True
  | [_] => True
  | first_val :: (second_val :: _) as rest =>
      first_val < second_val /\ strictly_ascending_Z rest
  end.

(**
  [strictly_ascending_Zb] decides [strictly_ascending_Z].

  Takes [values] ([list Z]) which is the sequence to check.
*)
Fixpoint strictly_ascending_Zb (values : list Z) : bool :=
  match values with
  | [] => true
  | [_] => true
  | first_val :: (second_val :: _) as rest =>
      (first_val <? second_val) && strictly_ascending_Zb rest
  end.

(**
  [strictly_ascending_Zb_sound] proves [strictly_ascending_Zb] sound.

  Takes [values] ([list Z]) which is the sequence to check.
*)
Lemma strictly_ascending_Zb_sound : forall values,
  strictly_ascending_Zb values = true -> strictly_ascending_Z values.
Proof.
  induction values as [| first_val rest IH].
  - intro Hasc.
    exact I.
  - destruct rest as [| second_val tail].
    + intro Hasc.
      exact I.
    + intro Hasc.
      simpl in Hasc.
      apply Bool.andb_true_iff in Hasc.
      destruct Hasc as [Hlt Hrest].
      simpl.
      split.
      * apply Z.ltb_lt.
        exact Hlt.
      * apply IH.
        exact Hrest.
Qed.

(**
  [section_valid] states the identifier, kind, and stride invariants of one schema
  section slot.

  Takes [slot_count] ([Z]) which is the total number of slots in the schema.
  Takes [section] ([pwk_section]) which is the section descriptor.
*)
Definition section_valid (slot_count : Z) (section : pwk_section) : Prop :=
  0 <= psec_slot section /\
  psec_slot section < slot_count /\
  ((psec_kind section = wire_section_kind_string /\
    psec_id section = wire_id_string_slab /\
    psec_stride section = 0) \/
   (psec_kind section = wire_section_kind_blob /\
    psec_id section = wire_id_blob_slab /\
    psec_stride section = 0) \/
   (psec_kind section = wire_section_kind_record /\
    wire_id_first_schema <= psec_id section /\
    psec_id section < wire_id_reserved_max /\
    0 < psec_stride section /\
    (wire_record_align | psec_stride section) /\
    strictly_ascending_Z (psec_strides section) /\
    Forall (fun stride_val => 0 < stride_val /\ (wire_record_align | stride_val))
      (psec_strides section)) \/
   (psec_kind section = wire_section_kind_vector /\
    wire_id_first_schema <= psec_id section /\
    psec_id section < wire_id_reserved_max /\
    0 < psec_stride section)).

(**
  [wf_section] decides [section_valid].

  Takes [slot_count] ([Z]) which is the total number of slots in the schema.
  Takes [section] ([pwk_section]) which is the section descriptor.
*)
Definition wf_section (slot_count : Z) (section : pwk_section) : bool :=
  (0 <=? psec_slot section) &&
  (psec_slot section <? slot_count) &&
  if psec_kind section =? wire_section_kind_string then
    (psec_id section =? wire_id_string_slab) && (psec_stride section =? 0)
  else if psec_kind section =? wire_section_kind_blob then
    (psec_id section =? wire_id_blob_slab) && (psec_stride section =? 0)
  else if psec_kind section =? wire_section_kind_record then
    (wire_id_first_schema <=? psec_id section) &&
    (psec_id section <? wire_id_reserved_max) &&
    (0 <? psec_stride section) &&
    dividesb wire_record_align (psec_stride section) &&
    strictly_ascending_Zb (psec_strides section) &&
    forallb
      (fun stride_val => (0 <? stride_val) && dividesb wire_record_align stride_val)
      (psec_strides section)
  else if psec_kind section =? wire_section_kind_vector then
    (wire_id_first_schema <=? psec_id section) &&
    (psec_id section <? wire_id_reserved_max) &&
    (0 <? psec_stride section)
  else
    false.

(**
  [wf_section_sound] proves [wf_section] sound for [section_valid].

  Takes [slot_count] ([Z]) which is the total number of slots in the schema.
  Takes [section] ([pwk_section]) which is the section descriptor.
*)
Lemma wf_section_sound : forall slot_count section,
  wf_section slot_count section = true -> section_valid slot_count section.
Proof.
  intros slot_count section Hwell_formed.
  unfold wf_section in Hwell_formed.
  rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as [Hslot Hbody].
  apply Bool.andb_true_iff in Hslot.
  destruct Hslot as [Hslot_low Hslot_high].
  unfold section_valid.
  split; [apply Z.leb_le; exact Hslot_low |].
  split; [apply Z.ltb_lt; exact Hslot_high |].
  destruct (Z.eqb_spec (psec_kind section) wire_section_kind_string) as [Hkind_str | _].
  - left.
    apply Bool.andb_true_iff in Hbody.
    destruct Hbody as [Hid Hstride].
    repeat split.
    + exact Hkind_str.
    + apply Z.eqb_eq.
      exact Hid.
    + apply Z.eqb_eq.
      exact Hstride.
  - destruct (Z.eqb_spec (psec_kind section) wire_section_kind_blob) as [Hkind_blob | _].
    + right.
      left.
      apply Bool.andb_true_iff in Hbody.
      destruct Hbody as [Hid Hstride].
      repeat split.
      * exact Hkind_blob.
      * apply Z.eqb_eq.
        exact Hid.
      * apply Z.eqb_eq.
        exact Hstride.
    + destruct (Z.eqb_spec (psec_kind section) wire_section_kind_record) as [Hkind_rec | _].
      * right.
        right.
        left.
        repeat rewrite Bool.andb_true_iff in Hbody.
        destruct Hbody as [[[[[Hid_low Hid_high] Hstride_pos] Hstride_div] Hasc] Hall].
        repeat split.
        -- exact Hkind_rec.
        -- apply Z.leb_le.
           exact Hid_low.
        -- apply Z.ltb_lt.
           exact Hid_high.
        -- apply Z.ltb_lt.
           exact Hstride_pos.
        -- exact (proj2 (dividesb_sound _ _ Hstride_div)).
        -- apply strictly_ascending_Zb_sound.
           exact Hasc.
        -- apply Forall_forall.
           intros stride_val Hstride_in.
           rewrite forallb_forall in Hall.
           specialize (Hall stride_val Hstride_in).
           apply Bool.andb_true_iff in Hall.
           destruct Hall as [Hpos Hdiv].
           split.
           ++ apply Z.ltb_lt.
              exact Hpos.
           ++ exact (proj2 (dividesb_sound _ _ Hdiv)).
      * destruct (Z.eqb_spec (psec_kind section) wire_section_kind_vector) as [Hkind_vec | _].
        -- right.
           right.
           right.
           repeat rewrite Bool.andb_true_iff in Hbody.
           destruct Hbody as [[Hid_low Hid_high] Hstride_pos].
           repeat split.
           ++ exact Hkind_vec.
           ++ apply Z.leb_le.
              exact Hid_low.
           ++ apply Z.ltb_lt.
              exact Hid_high.
           ++ apply Z.ltb_lt.
              exact Hstride_pos.
        -- discriminate.
Qed.

(**
  [field_disjoint_from_pads] states that [field] does not overlap any padding span in
  [pads].

  Takes [field] ([pwk_field]) which is the field specification.
  Takes [pads] ([list pwk_pad]) which is the list of padding spans.
*)
Definition field_disjoint_from_pads (field : pwk_field) (pads : list pwk_pad) : Prop :=
  Forall
    (fun pad =>
      ranges_disjoint (pf_offset field) (pf_size field) (pp_offset pad) (pp_length pad))
    pads.

(**
  [field_disjoint_from_padsb] decides [field_disjoint_from_pads].

  Takes [field] ([pwk_field]) which is the field specification.
  Takes [pads] ([list pwk_pad]) which is the list of padding spans.
*)
Definition field_disjoint_from_padsb (field : pwk_field) (pads : list pwk_pad) : bool :=
  forallb
    (fun pad =>
      ranges_disjointb (pf_offset field) (pf_size field) (pp_offset pad) (pp_length pad))
    pads.

(**
  [field_disjoint_from_padsb_sound] proves [field_disjoint_from_padsb] sound.

  Takes [field] ([pwk_field]) which is the field specification.
  Takes [pads] ([list pwk_pad]) which is the list of padding spans.
*)
Lemma field_disjoint_from_padsb_sound : forall field pads,
  field_disjoint_from_padsb field pads = true ->
  field_disjoint_from_pads field pads.
Proof.
  intros field pads Hdisj.
  unfold field_disjoint_from_pads.
  apply Forall_forall.
  intros pad Hpad.
  unfold field_disjoint_from_padsb in Hdisj.
  rewrite forallb_forall in Hdisj.
  apply ranges_disjointb_sound.
  exact (Hdisj pad Hpad).
Qed.

(**
  [record_pads] collects all padding spans across every epoch of [record].

  Takes [record] ([pwk_record]) which is the record specification.
*)
Definition record_pads (record : pwk_record) : list pwk_pad :=
  flat_map pe_pads (pr_epochs record).

(**
  [record_valid] states all layout invariants for one record table.

  Takes [slot_count] ([Z]) which is the total number of schema slots.
  Takes [record] ([pwk_record]) which is the record specification.
*)
Definition record_valid (slot_count : Z) (record : pwk_record) : Prop :=
  0 <= pr_slot record /\
  pr_slot record < slot_count /\
  wire_id_first_schema <= pr_section_id record /\
  pr_section_id record < wire_id_reserved_max /\
  0 < pr_epoch0_stride record /\
  (wire_record_align | pr_epoch0_stride record) /\
  pr_epoch0_stride record <= pr_latest_stride record /\
  (wire_record_align | pr_latest_stride record) /\
  Forall (field_layout_valid slot_count) (pr_fields record) /\
  pairwise_disjoint (pr_fields record) /\
  Forall epoch_valid (pr_epochs record) /\
  Forall (fun field => field_disjoint_from_pads field (record_pads record))
    (pr_fields record).

(**
  [wf_record] decides [record_valid].

  Takes [slot_count] ([Z]) which is the total number of schema slots.
  Takes [record] ([pwk_record]) which is the record specification.
*)
Definition wf_record (slot_count : Z) (record : pwk_record) : bool :=
  let pads := record_pads record in
  (0 <=? pr_slot record) &&
  (pr_slot record <? slot_count) &&
  (wire_id_first_schema <=? pr_section_id record) &&
  (pr_section_id record <? wire_id_reserved_max) &&
  (0 <? pr_epoch0_stride record) &&
  dividesb wire_record_align (pr_epoch0_stride record) &&
  (pr_epoch0_stride record <=? pr_latest_stride record) &&
  dividesb wire_record_align (pr_latest_stride record) &&
  forallb (wf_field slot_count) (pr_fields record) &&
  pairwise_disjointb (pr_fields record) &&
  forallb wf_epoch (pr_epochs record) &&
  forallb (fun field => field_disjoint_from_padsb field pads) (pr_fields record).

(**
  [wf_record_sound] proves [wf_record] sound for [record_valid].

  Takes [slot_count] ([Z]) which is the total number of schema slots.
  Takes [record] ([pwk_record]) which is the record specification.
*)
Lemma wf_record_sound : forall slot_count record,
  wf_record slot_count record = true -> record_valid slot_count record.
Proof.
  intros slot_count record Hwell_formed.
  unfold wf_record in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as
    [[[[[[[[[[[Hslot_low Hslot_high] Hid_low] Hid_high] He0_pos] He0_div]
      Hstride_le] Hlatest_div] Hfields] Hdisj] Hepochs] Hfield_pads].
  unfold record_valid.
  repeat split.
  - apply Z.leb_le.
    exact Hslot_low.
  - apply Z.ltb_lt.
    exact Hslot_high.
  - apply Z.leb_le.
    exact Hid_low.
  - apply Z.ltb_lt.
    exact Hid_high.
  - apply Z.ltb_lt.
    exact He0_pos.
  - exact (proj2 (dividesb_sound _ _ He0_div)).
  - apply Z.leb_le.
    exact Hstride_le.
  - exact (proj2 (dividesb_sound _ _ Hlatest_div)).
  - apply Forall_forall.
    intros field Hfield.
    rewrite forallb_forall in Hfields.
    apply wf_field_sound.
    exact (Hfields field Hfield).
  - apply pairwise_disjointb_sound.
    exact Hdisj.
  - apply Forall_forall.
    intros epoch Hepoch.
    rewrite forallb_forall in Hepochs.
    apply wf_epoch_sound.
    exact (Hepochs epoch Hepoch).
  - apply Forall_forall.
    intros field Hfield.
    rewrite forallb_forall in Hfield_pads.
    apply field_disjoint_from_padsb_sound.
    exact (Hfield_pads field Hfield).
Qed.

(**
  [schema_layout_invariant] is the top-level propositional layout invariant for a
  complete [.pwk] schema.

  Takes [schema] ([pwk_schema]) which is the schema specification.
*)
Definition schema_layout_invariant (schema : pwk_schema) : Prop :=
  Z.of_nat (length (ps_sections schema)) = ps_slot_count schema /\
  strictly_ascending_Z (map psec_id (ps_sections schema)) /\
  Forall (section_valid (ps_slot_count schema)) (ps_sections schema) /\
  Forall (record_valid (ps_slot_count schema)) (ps_records schema) /\
  (ps_string_slot schema = -1 \/
    (0 <= ps_string_slot schema /\ ps_string_slot schema < ps_slot_count schema)) /\
  (ps_blob_slot schema = -1 \/
    (0 <= ps_blob_slot schema /\ ps_blob_slot schema < ps_slot_count schema)).

(**
  [wf_schema] decides [schema_layout_invariant].

  Takes [schema] ([pwk_schema]) which is the schema specification.
*)
Definition wf_schema (schema : pwk_schema) : bool :=
  (Z.of_nat (length (ps_sections schema)) =? ps_slot_count schema) &&
  strictly_ascending_Zb (map psec_id (ps_sections schema)) &&
  forallb (wf_section (ps_slot_count schema)) (ps_sections schema) &&
  forallb (wf_record (ps_slot_count schema)) (ps_records schema) &&
  ((ps_string_slot schema =? -1) ||
    ((0 <=? ps_string_slot schema) && (ps_string_slot schema <? ps_slot_count schema))) &&
  ((ps_blob_slot schema =? -1) ||
    ((0 <=? ps_blob_slot schema) && (ps_blob_slot schema <? ps_slot_count schema))).

(**
  [wf_schema_sound] proves [wf_schema] sound for [schema_layout_invariant] with zero
  axioms.

  Takes [schema] ([pwk_schema]) which is the schema specification.
*)
Theorem wf_schema_sound : forall schema,
  wf_schema schema = true -> schema_layout_invariant schema.
Proof.
  intros schema Hwell_formed.
  unfold wf_schema in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as [[[[[Hlength Hasc] Hsections] Hrecords] Hstring_slot] Hblob_slot].
  unfold schema_layout_invariant.
  repeat split.
  - apply Z.eqb_eq.
    exact Hlength.
  - apply strictly_ascending_Zb_sound.
    exact Hasc.
  - apply Forall_forall.
    intros section Hsection.
    rewrite forallb_forall in Hsections.
    apply wf_section_sound.
    exact (Hsections section Hsection).
  - apply Forall_forall.
    intros record Hrecord.
    rewrite forallb_forall in Hrecords.
    apply wf_record_sound.
    exact (Hrecords record Hrecord).
  - apply Bool.orb_true_iff in Hstring_slot.
    destruct Hstring_slot as [Hnone | Hrange].
    + left.
      apply Z.eqb_eq.
      exact Hnone.
    + right.
      apply Bool.andb_true_iff in Hrange.
      destruct Hrange as [Hlow Hhigh].
      split.
      * apply Z.leb_le.
        exact Hlow.
      * apply Z.ltb_lt.
        exact Hhigh.
  - apply Bool.orb_true_iff in Hblob_slot.
    destruct Hblob_slot as [Hnone | Hrange].
    + left.
      apply Z.eqb_eq.
      exact Hnone.
    + right.
      apply Bool.andb_true_iff in Hrange.
      destruct Hrange as [Hlow Hhigh].
      split.
      * apply Z.leb_le.
        exact Hlow.
      * apply Z.ltb_lt.
        exact Hhigh.
Qed.
