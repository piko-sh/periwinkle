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

From Stdlib Require Import ZArith List Permutation Lia.
Import ListNotations.
Open Scope Z_scope.

(**
  [align_up] rounds a byte offset up to the nearest multiple of a positive alignment.

  Takes [offset] ([Z]) which is the byte offset to align.
  Takes [alignment] ([Z]) which is the positive alignment in bytes.
*)
Definition align_up (offset alignment : Z) : Z :=
  ((offset + alignment - 1) / alignment) * alignment.

(**
  [align_up_ge] proves that rounding up never moves an offset backwards.

  Takes [offset] ([Z]) which is the input offset.
  Takes [alignment] ([Z]) which is the positive alignment.
*)
Lemma align_up_ge : forall offset alignment,
  0 < alignment ->
  offset <= align_up offset alignment.
Proof.
  intros offset alignment Halign.
  unfold align_up.
  pose proof (Z.div_mod (offset + alignment - 1) alignment ltac:(lia)).
  pose proof (Z.mod_pos_bound (offset + alignment - 1) alignment Halign).
  nia.
Qed.

(**
  [align_up_mono] proves that [align_up] is monotone in the offset for a fixed
  positive alignment.

  Takes [offset1] and [offset2] ([Z]) which are the ordered offsets.
  Takes [alignment] ([Z]) which is the positive alignment.
*)
Lemma align_up_mono : forall offset1 offset2 alignment,
  0 < alignment ->
  offset1 <= offset2 ->
  align_up offset1 alignment <= align_up offset2 alignment.
Proof.
  intros offset1 offset2 alignment Halign Horder.
  unfold align_up.
  apply Z.mul_le_mono_nonneg_r; [lia |].
  apply Z.div_le_mono; lia.
Qed.

(**
  [layout_cursor] computes the ending byte offset after placing each [(size, align)]
  field in order starting from [cursor].

  Takes [cursor] ([Z]) which is the starting byte offset.
  Takes [fields] ([list (Z * Z)]) which holds the [(size, align)] pairs of the fields.
*)
Fixpoint layout_cursor (cursor : Z) (fields : list (Z * Z)) : Z :=
  match fields with
  | []                                => cursor
  | (field_size, field_align) :: rest =>
      layout_cursor (align_up cursor field_align + field_size) rest
  end.

(**
  [sum_sizes] totals the raw field sizes in a field list without padding.

  Takes [fields] ([list (Z * Z)]) which holds the [(size, align)] pairs of the fields.
*)
Fixpoint sum_sizes (fields : list (Z * Z)) : Z :=
  match fields with
  | []                     => 0
  | (field_size, _) :: rest => field_size + sum_sizes rest
  end.

(**
  [max_align] computes the maximum alignment required across a field list, defaulting
  to 1 for an empty struct.

  Takes [fields] ([list (Z * Z)]) which holds the [(size, align)] pairs of the fields.
*)
Fixpoint max_align (fields : list (Z * Z)) : Z :=
  match fields with
  | []                      => 1
  | (_, field_align) :: rest => Z.max field_align (max_align rest)
  end.

(**
  [struct_size] computes the padded total size of a struct laid out in the order of
  [fields], rounded up to [max_align fields].

  Takes [fields] ([list (Z * Z)]) which holds the [(size, align)] pairs of the fields.
*)
Definition struct_size (fields : list (Z * Z)) : Z :=
  align_up (layout_cursor 0 fields) (max_align fields).

(**
  [max_align_pos] proves that [max_align] is always strictly positive.

  Takes [fields] ([list (Z * Z)]) which holds the [(size, align)] pairs of the fields.
*)
Lemma max_align_pos : forall fields, 0 < max_align fields.
Proof.
  induction fields as [| [field_size field_align] rest IH]; simpl; lia.
Qed.

(**
  [layout_cursor_ge_sum] proves that laying out fields with alignment padding reaches
  at least [cursor + sum_sizes fields].

  Takes [fields] ([list (Z * Z)]) which holds the [(size, align)] pairs of the fields.
  Takes [cursor] ([Z]) which is the starting byte offset.
*)
Lemma layout_cursor_ge_sum : forall fields cursor,
  Forall (fun field => 0 <= fst field /\ 0 < snd field) fields ->
  cursor + sum_sizes fields <= layout_cursor cursor fields.
Proof.
  induction fields as [| [field_size field_align] rest IH];
    intros cursor Hvalid; simpl in *.
  - lia.
  - inversion Hvalid as [| ? ? [Hsize Halign] Hrest]; subst.
    pose proof (align_up_ge cursor field_align Halign).
    specialize (IH (align_up cursor field_align + field_size) Hrest).
    lia.
Qed.

(**
  [sum_sizes_perm] proves that permuting the fields leaves [sum_sizes] unchanged.

  Takes [fields] and [permuted] ([list (Z * Z)]) which are permutations of each other.
*)
Lemma sum_sizes_perm : forall fields permuted,
  Permutation fields permuted ->
  sum_sizes fields = sum_sizes permuted.
Proof.
  induction 1; simpl.
  - reflexivity.
  - destruct x.
    lia.
  - destruct x, y.
    lia.
  - lia.
Qed.

(**
  [max_align_perm] proves that permuting the fields leaves [max_align] unchanged.

  Takes [fields] and [permuted] ([list (Z * Z)]) which are permutations of each other.
*)
Lemma max_align_perm : forall fields permuted,
  Permutation fields permuted ->
  max_align fields = max_align permuted.
Proof.
  induction 1; simpl.
  - reflexivity.
  - destruct x.
    lia.
  - destruct x, y.
    lia.
  - lia.
Qed.

(**
  [minimal_struct_size_lower_bound] proves that no field permutation can produce a
  smaller padded struct size than [align_up (sum_sizes fields) (max_align fields)].

  Takes [fields] and [permuted] ([list (Z * Z)]) which are permutations of the struct
  fields.
*)
Theorem minimal_struct_size_lower_bound : forall fields permuted,
  Permutation fields permuted ->
  Forall (fun field => 0 <= fst field /\ 0 < snd field) fields ->
  align_up (sum_sizes fields) (max_align fields) <= struct_size permuted.
Proof.
  intros fields permuted Hperm Hvalid.
  unfold struct_size.
  rewrite (sum_sizes_perm fields permuted Hperm).
  rewrite (max_align_perm fields permuted Hperm).
  apply align_up_mono; [apply max_align_pos |].
  assert (Hvalid_perm : Forall (fun field => 0 <= fst field /\ 0 < snd field) permuted)
    by (eapply Permutation_Forall; eassumption).
  pose proof (layout_cursor_ge_sum permuted 0 Hvalid_perm).
  lia.
Qed.

(**
  [align_up_multiple] proves that an offset already divisible by a positive alignment
  is unchanged by [align_up].

  Takes [offset] ([Z]) which is the already-aligned byte offset.
  Takes [alignment] ([Z]) which is the positive alignment.
*)
Lemma align_up_multiple : forall offset alignment,
  0 < alignment ->
  (alignment | offset) ->
  align_up offset alignment = offset.
Proof.
  intros offset alignment Halign [factor Hfactor].
  subst offset.
  unfold align_up.
  replace (factor * alignment + alignment - 1)
    with (factor * alignment + (alignment - 1)) by lia.
  rewrite Z.div_add_l by lia.
  rewrite Z.div_small by lia.
  lia.
Qed.

(**
  [aligned_descending] holds when every field in [fields] has positive alignment
  dividing both its starting cursor and its own size, so no internal padding is
  inserted.

  Takes [cursor] ([Z]) which is the starting byte offset.
  Takes [fields] ([list (Z * Z)]) which holds the [(size, align)] pairs of the fields.
*)
Fixpoint aligned_descending (cursor : Z) (fields : list (Z * Z)) : Prop :=
  match fields with
  | []                                => True
  | (field_size, field_align) :: rest =>
      0 < field_align /\
      (field_align | cursor) /\
      (field_align | field_size) /\
      aligned_descending (cursor + field_size) rest
  end.

(**
  [layout_cursor_exact_when_aligned] proves that an [aligned_descending] field list
  incurs zero internal padding.

  Takes [fields] ([list (Z * Z)]) which holds the [(size, align)] pairs of the fields.
  Takes [cursor] ([Z]) which is the starting byte offset.
*)
Lemma layout_cursor_exact_when_aligned : forall fields cursor,
  aligned_descending cursor fields ->
  layout_cursor cursor fields = cursor + sum_sizes fields.
Proof.
  induction fields as [| [field_size field_align] rest IH];
    intros cursor Haligned; simpl in *.
  - lia.
  - destruct Haligned as [Halign [Hcursor [Hsize Hrest]]].
    rewrite (align_up_multiple cursor field_align Halign Hcursor).
    rewrite (IH (cursor + field_size) Hrest).
    lia.
Qed.

(**
  [aligned_layout_achieves_lower_bound] proves that a padding-free descending layout
  attains the exact [minimal_struct_size_lower_bound].

  Takes [fields] ([list (Z * Z)]) which holds the [(size, align)] pairs of the fields.
*)
Theorem aligned_layout_achieves_lower_bound : forall fields,
  aligned_descending 0 fields ->
  struct_size fields = align_up (sum_sizes fields) (max_align fields).
Proof.
  intros fields Haligned.
  unfold struct_size.
  rewrite (layout_cursor_exact_when_aligned fields 0 Haligned).
  rewrite Z.add_0_l.
  reflexivity.
Qed.
