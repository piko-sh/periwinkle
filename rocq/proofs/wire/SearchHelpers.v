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

From Stdlib Require Import ZArith String Bool List Lia.
From RocqHopper.RH Require Import ApiV2Slices.
From RocqHopper.Profiles.Go Require Import GoEffectsTotal.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [entry_all_of_vc] proves contract correctness, panic-freedom, and progress
  for a Go entry function from one strict verification condition pass with
  [Pn = False].

  Takes [func] ([GoEffects.func]) which is the entry function under proof.
  Takes [pre] ([GoEffects.args -> Memory.heap -> Prop]) which is the entry
  precondition.
  Takes [post] ([GoEffects.args -> Memory.heap -> list Memory.mem_value ->
  Memory.heap -> Prop]) which is the entry postcondition.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
*)
Theorem entry_all_of_vc func pre post specs invs :
  GoEffects.check_function func = true ->
  GoEffectsExt.program_vc_h
    (GoEffects.program func)
    (EntryHeap.with_entry func pre post specs)
    False true 5 invs (E.functions (GoEffects.program func)) ->
  EntryHeap.holds func pre post /\
  EntryHeap.never_panics func pre /\
  EntryHeap.never_stuck func pre.
Proof.
  intros Hcheck Hvc.
  repeat split.
  - intros args initial results heap Hpre (gen & vals & steps & final & Hargs & Hsteps).
    set (specs' := EntryHeap.with_entry func pre post specs) in *.
    destruct (E.prepare_function (GoEffects.program func)
                (GoEffects.entry func) [] vals) as [frame | err] eqn:Hprep.
    + apply (GoEffectsExt.safe_steps
               (GoEffects.program func) specs' False true 5 invs
               (post args initial) gen (GoEffectsExt.mode5 true)
               Hvc steps _ _ Hsteps).
      apply (EntryHeap.start_safe_with_heap
               func specs' False true 5 invs _ args vals initial Hvc Hargs).
      * intros _.
        exists frame.
        exact Hprep.
      * unfold specs'.
        rewrite EntryHeap.entry_here.
        exact Hpre.
      * unfold specs'.
        rewrite EntryHeap.entry_here.
        cbn.
        auto.
    + unfold E.start_with_heap in Hsteps.
      rewrite Hprep in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - intros gen args vals initial Hpre Hargs steps payload heap Hsteps.
    set (specs' := EntryHeap.with_entry func pre post specs) in *.
    destruct (E.prepare_function (GoEffects.program func)
                (GoEffects.entry func) [] vals) as [frame | err] eqn:Hprep.
    + apply (GoEffectsExt.safe_steps
               (GoEffects.program func) specs' False true 5 invs
               (fun _ _ => True) gen (GoEffectsExt.mode5 true)
               Hvc steps _ _ Hsteps).
      apply (EntryHeap.start_safe_with_heap
               func specs' False true 5 invs _ args vals initial Hvc Hargs).
      * intros _.
        exists frame.
        exact Hprep.
      * unfold specs'.
        rewrite EntryHeap.entry_here.
        exact Hpre.
      * cbn.
        auto.
    + unfold E.start_with_heap in Hsteps.
      rewrite Hprep in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - exact (EntryHeap.nostuck_of_vc func pre post False specs invs Hcheck Hvc).
Qed.

(**
  [same_shape_interface] proves that two well-typed interface values have the
  same runtime shape without destructing [Memory.mem_value] directly.

  Takes [first_val] ([Memory.mem_value]) which is the first interface value.
  Takes [second_val] ([Memory.mem_value]) which is the second interface value.
*)
Lemma same_shape_interface first_val second_val :
  Memory.typed Memory.Interface first_val = true ->
  Memory.typed Memory.Interface second_val = true ->
  StringOps4.H.same_shape first_val second_val = true.
Proof.
  intros Hfirst Hsecond.
  destruct (EntryHeap.typed_interface_inv _ Hfirst) as [? [-> Hvalid_first]].
  destruct (EntryHeap.typed_interface_inv _ Hsecond) as [? [-> Hvalid_second]].
  unfold StringOps4.H.same_shape.
  cbn in Hvalid_first, Hvalid_second |- *.
  rewrite Hvalid_first, Hvalid_second.
  reflexivity.
Qed.

(**
  [same_shape_word] proves that two well-typed word values of the same kind
  have the same runtime shape.

  Takes [kind] ([Words.kind]) which is the shared word kind.
  Takes [first_val] ([Memory.mem_value]) which is the first word value.
  Takes [second_val] ([Memory.mem_value]) which is the second word value.
*)
Lemma same_shape_word kind first_val second_val :
  Memory.typed (Memory.Word kind) first_val = true ->
  Memory.typed (Memory.Word kind) second_val = true ->
  StringOps4.H.same_shape first_val second_val = true.
Proof.
  intros Hfirst Hsecond.
  destruct (EntryHeap.typed_word_inv _ _ Hfirst) as [? [-> Hvalid_first]].
  destruct (EntryHeap.typed_word_inv _ _ Hsecond) as [? [-> Hvalid_second]].
  unfold StringOps4.H.same_shape, Words.value_validb.
  cbn.
  rewrite (proj2 (Words.kind_eqb_true_iff kind kind) eq_refl).
  rewrite Hvalid_first, Hvalid_second.
  reflexivity.
Qed.

(**
  [same_shape_int] proves that two well-typed integer scalar values have the
  same runtime shape.

  Takes [first_val] ([Memory.mem_value]) which is the first integer value.
  Takes [second_val] ([Memory.mem_value]) which is the second integer value.
*)
Lemma same_shape_int first_val second_val :
  Memory.typed (Memory.Scalar Core.TInt) first_val = true ->
  Memory.typed (Memory.Scalar Core.TInt) second_val = true ->
  StringOps4.H.same_shape first_val second_val = true.
Proof.
  intros Hfirst Hsecond.
  destruct (EntryHeap.typed_int_inv _ Hfirst) as [? [-> _]].
  destruct (EntryHeap.typed_int_inv _ Hsecond) as [? [-> _]].
  reflexivity.
Qed.

(**
  [byte_slice_ok] states that a memory value is a well-formed byte slice header
  backed by byte-range elements in the given sequential heap.

  Takes [heap] ([Memory.heap]) which holds the backing slice blocks.
  Takes [slice_val] ([Memory.mem_value]) which is the slice header value.
*)
Definition byte_slice_ok (heap : Memory.heap) (slice_val : Memory.mem_value) : Prop :=
  Memory.typed Memory.Interface slice_val = true /\
  (SliceOps.len (SliceOps.hdr_raw slice_val) <=
   SliceOps.cap (SliceOps.hdr_raw slice_val))%nat /\
  Z.of_nat (SliceOps.cap (SliceOps.hdr_raw slice_val)) < Core.int64_half /\
  (SliceOps.off (SliceOps.hdr_raw slice_val) +
   SliceOps.cap (SliceOps.hdr_raw slice_val) <=
   List.length (SliceOps.contents heap (SliceOps.blk (SliceOps.hdr_raw slice_val))))%nat /\
  SliceOps.elems_in 0 256
    (SliceOps.contents heap (SliceOps.blk (SliceOps.hdr_raw slice_val))).

(**
  [hdr_raw_val] simplifies [SliceOps.hdr_raw] applied to an encoded owned slice
  header value.

  Takes [block] ([nat]) which is the backing heap block index.
  Takes [offset] ([nat]) which is the starting element offset.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
*)
Lemma hdr_raw_val block offset length capacity :
  SliceOps.hdr_raw
    (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)) =
  SliceOps.Hdr (Some block) offset length capacity.
Proof.
  unfold SliceOps.value_of, SliceOps.hdr_raw.
  cbn.
  reflexivity.
Qed.

(**
  [own_byte_slice] evaluates [#slice.own] on an entry byte slice, producing a
  well-formed owned slice while preserving [SliceOps.contents] everywhere.

  Takes [gen] ([SliceOps.gen]) which is the slice operation generator state.
  Takes [heap] ([Memory.heap]) which is the pre-call heap.
  Takes [slice_val] ([Memory.mem_value]) which is the entry byte slice value.
*)
Lemma own_byte_slice gen heap slice_val :
  ((exists block offset length capacity,
      SliceOps.hdr_opt slice_val = Some (block, offset, length, capacity) /\
      (offset + capacity <= List.length (SliceOps.contents heap (Some block)))%nat /\
      SliceOps.ints_ok (SliceOps.contents heap (Some block)) /\
      (length <= capacity)%nat /\
      Z.of_nat capacity < Core.int64_half) \/
   (SliceOps.hdr_opt slice_val = None /\
    slice_val = Memory.InterfaceValue None)) ->
  SliceOps.hin heap slice_val 0 256 ->
  exists slice_val' heap',
    SliceOps.eval gen SliceOps.Own [slice_val] heap =
      SliceOps.Values [slice_val'] heap' /\
    byte_slice_ok heap' slice_val' /\
    SliceOps.elements heap' (SliceOps.hdr_raw slice_val') =
      SliceOps.hview heap slice_val /\
    (forall block, SliceOps.contents heap' block = SliceOps.contents heap block).
Proof.
  intros Hreg Hin.
  unfold SliceOps.eval, SliceOps.hin in *.
  destruct Hreg as [(block & offset & length & capacity & Hhdr & Hcapacity & _ & Hle & Hlt)
                   | [Hhdr Hnil]].
  - rewrite Hhdr in *.
    exists (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)), heap.
    split; [reflexivity |].
    split.
    + unfold byte_slice_ok.
      rewrite hdr_raw_val.
      cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
      split; [apply SliceOps.value_of_typed |].
      split; [exact Hle |].
      split; [exact Hlt |].
      split; [exact Hcapacity |].
      exact Hin.
    + split.
      * unfold SliceOps.elements.
        rewrite hdr_raw_val.
        rewrite (SliceOps.hview_hdr heap slice_val block offset length capacity Hhdr).
        cbn [SliceOps.blk SliceOps.off SliceOps.len].
        symmetry.
        apply SliceOps.window_segment.
        lia.
      * reflexivity.
  - rewrite Hhdr in *.
    subst slice_val.
    set (heap' := (heap ++ [SliceOps.block []])%list).
    assert (Hsame : forall block,
              SliceOps.contents heap' block = SliceOps.contents heap block).
    {
      intros [block |]; [| reflexivity].
      destruct (Nat.lt_trichotomy block (List.length heap)) as [Hlt | [-> | Hgt]].
      - apply SliceOps.contents_app_lt.
        exact Hlt.
      - unfold heap'.
        rewrite SliceOps.contents_block_at.
        unfold SliceOps.contents.
        rewrite (proj2 (nth_error_None heap (List.length heap)) ltac:(lia)).
        reflexivity.
      - unfold heap'.
        replace block with (List.length heap + (block - List.length heap))%nat by lia.
        rewrite SliceOps.contents_app_past.
        unfold SliceOps.contents.
        rewrite (proj2 (nth_error_None heap
                   (List.length heap + (block - List.length heap))) ltac:(lia)).
        destruct (block - List.length heap)%nat as [| [| rem]] eqn:Hdiff.
        + lia.
        + reflexivity.
        + reflexivity.
    }
    exists (SliceOps.value_of (SliceOps.Hdr (Some (List.length heap)) 0 0 0)), heap'.
    split; [reflexivity |].
    split.
    + unfold byte_slice_ok.
      rewrite hdr_raw_val.
      cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
      split; [apply SliceOps.value_of_typed |].
      split; [lia |].
      split; [unfold Core.int64_half; lia |].
      split; [lia |].
      unfold heap'.
      rewrite SliceOps.contents_block_at.
      constructor.
    + split.
      * unfold SliceOps.elements, SliceOps.segment, SliceOps.hview.
        rewrite hdr_raw_val.
        cbn.
        reflexivity.
      * exact Hsame.
Qed.

(**
  [decode_le16_bytes] gives the exact value, range bounds, and low/high byte
  decomposition for a 16-bit little-endian decode of two bytes.

  Takes [low_byte] ([Z]) which is the first byte.
  Takes [high_byte] ([Z]) which is the second byte.
*)
Lemma decode_le16_bytes low_byte high_byte :
  0 <= low_byte < 256 ->
  0 <= high_byte < 256 ->
  SliceOps.decode_le SliceOps.EW16 [low_byte; high_byte] =
    low_byte + high_byte * 256 /\
  0 <= low_byte + high_byte * 256 < 65536 /\
  Z.land (low_byte + high_byte * 256) 255 = low_byte /\
  Z.shiftr (low_byte + high_byte * 256) 8 = high_byte.
Proof.
  intros Hlow Hhigh.
  unfold SliceOps.decode_le.
  rewrite (Z.mod_small low_byte 256) by lia.
  rewrite (Z.mod_small high_byte 256) by lia.
  split; [reflexivity |].
  split; [lia |].
  split.
  - change 255 with (Z.ones 8).
    rewrite Z.land_ones by lia.
    change (2 ^ 8) with 256.
    rewrite Z.mod_add by lia.
    apply Z.mod_small.
    lia.
  - rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 8) with 256.
    rewrite Z.div_add by lia.
    rewrite Z.div_small by lia.
    lia.
Qed.

(**
  [take_bytes_2_nth] expresses taking the first two bytes of a list of at least
  two elements via [nth].

  Takes [bytes] ([list Z]) which is the input byte list.
*)
Lemma take_bytes_2_nth bytes :
  (2 <= List.length bytes)%nat ->
  SliceOps.take_bytes 2 bytes = [nth 0 bytes 0; nth 1 bytes 0].
Proof.
  unfold SliceOps.take_bytes.
  destruct bytes as [| first [| second rest]]; cbn; try lia.
  reflexivity.
Qed.

(**
  [decode_le32_range] bounds the result of decoding a 32-bit little-endian
  unsigned integer within the [uint32] range.

  Takes [bytes] ([list Z]) which is the byte sequence passed to the decoder.
*)
Lemma decode_le32_range bytes :
  0 <= SliceOps.decode_le SliceOps.EW32 bytes < 4294967296.
Proof.
  destruct bytes as [| b0 [| b1 [| b2 [| b3 [| ? ?]]]]];
    unfold SliceOps.decode_le; try lia.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b1 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b2 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b3 256 ltac:(lia)).
  lia.
Qed.

(**
  [decode_le64_range] bounds the result of decoding a 64-bit little-endian
  unsigned integer within the [uint64] range.

  Takes [bytes] ([list Z]) which is the byte sequence passed to the decoder.
*)
Lemma decode_le64_range bytes :
  0 <= SliceOps.decode_le SliceOps.EW64 bytes < 18446744073709551616.
Proof.
  destruct bytes as [| b0 [| b1 [| b2 [| b3 [| b4 [| b5 [| b6 [| b7 [| ? ?]]]]]]]]];
    unfold SliceOps.decode_le; try lia.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b1 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b2 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b3 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b4 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b5 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b6 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b7 256 ltac:(lia)).
  lia.
Qed.

(**
  [shiftr_1_mid] proves that the shifted midpoint [(low + high) >> 1] lies
  within [[low, high)] and strictly shrinks either half of the interval.

  Takes [low] ([Z]) which is the inclusive lower bound.
  Takes [high] ([Z]) which is the exclusive upper bound.
*)
Lemma shiftr_1_mid low high :
  0 <= low < high ->
  low <= Z.shiftr (low + high) 1 < high /\
  Z.shiftr (low + high) 1 - low < high - low /\
  high - (Z.shiftr (low + high) 1 + 1) < high - low.
Proof.
  intros Hbounds.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 1) with 2.
  pose proof (Z.div_mod (low + high) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (low + high) 2 ltac:(lia)).
  lia.
Qed.

(**
  [quot_2_mid] proves that the overflow-safe midpoint
  [low + Z.quot (high - low) 2] lies within [[low, high)] and strictly shrinks
  either half of the interval.

  Takes [low] ([Z]) which is the inclusive lower bound.
  Takes [high] ([Z]) which is the exclusive upper bound.
*)
Lemma quot_2_mid low high :
  0 <= low < high ->
  low <= low + Z.quot (high - low) 2 < high /\
  (low + Z.quot (high - low) 2) - low < high - low /\
  high - (low + Z.quot (high - low) 2 + 1) < high - low.
Proof.
  intros Hbounds.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod (high - low) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (high - low) 2 ltac:(lia)).
  lia.
Qed.

(**
  [shiftr_16_u32] bounds the upper 16 bits of an unsigned 32-bit integer within
  the [uint16] range.

  Takes [word] ([Z]) which is the unsigned 32-bit value.
*)
Lemma shiftr_16_u32 word :
  0 <= word < 4294967296 ->
  0 <= Z.shiftr word 16 < 65536.
Proof.
  intros Hbounds.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 16) with 65536.
  split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; lia.
Qed.

(**
  [shiftr_32_u64] bounds the upper 32 bits of an unsigned 64-bit integer within
  the [uint32] range.

  Takes [word] ([Z]) which is the unsigned 64-bit value.
*)
Lemma shiftr_32_u64 word :
  0 <= word < 18446744073709551616 ->
  0 <= Z.shiftr word 32 < 4294967296.
Proof.
  intros Hbounds.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 32) with 4294967296.
  split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; lia.
Qed.

(**
  [frozen_cap_eq_len] proves that a frozen slice with no extra tail has
  capacity equal to its length.

  Takes [elems] ([list Z]) which are the frozen slice elements.
*)
Lemma frozen_cap_eq_len elems :
  RSE.capacity (GoSlices.seq_of (Some (SliceOps.frozen elems []))) =
  RSE.length (GoSlices.seq_of (Some (SliceOps.frozen elems []))).
Proof.
  unfold GoSlices.seq_of, RSE.capacity, RSE.length, RSE.elems, RSE.cap,
         SliceOps.view, SliceOps.vcap, SliceOps.frozen.
  cbn.
  rewrite ?length_firstn, ?app_nil_r, !List.length_map.
  lia.
Qed.

(**
  [keys_sorted] states that an indexed sequence of byte-slice keys is
  non-decreasing under [SliceOps.lex_compare] across [[0, count)].

  Takes [key_at] ([Z -> list Z]) which maps an index to its key bytes.
  Takes [count] ([Z]) which is the number of indexed keys.
*)
Definition keys_sorted (key_at : Z -> list Z) (count : Z) : Prop :=
  forall idx1 idx2,
    0 <= idx1 < idx2 ->
    idx2 < count ->
    SliceOps.lex_compare (key_at idx1) (key_at idx2) <= 0.

(**
  [lex_lt_trans_left] composes a non-strict and a strict lexicographic
  comparison to yield a strict comparison.

  Takes [first_key] ([list Z]) which is the smallest key.
  Takes [mid_key] ([list Z]) which is the middle key.
  Takes [last_key] ([list Z]) which is the largest key.
*)
Lemma lex_lt_trans_left first_key mid_key last_key :
  SliceOps.lex_compare first_key mid_key <= 0 ->
  SliceOps.lex_compare mid_key last_key < 0 ->
  SliceOps.lex_compare first_key last_key < 0.
Proof.
  intros Hle Hlt.
  destruct (Z.eq_dec (SliceOps.lex_compare first_key mid_key) 0) as [Heq | Hne].
  - apply SliceOps.lex_compare_eq_0_iff in Heq.
    subst mid_key.
    exact Hlt.
  - apply (SliceOps.lex_compare_trans first_key mid_key last_key); lia.
Qed.

(**
  [lex_ge_trans_right] transfers a lower bound from a smaller key to a larger
  key under [SliceOps.lex_compare].

  Takes [small_key] ([list Z]) which is the smaller key.
  Takes [large_key] ([list Z]) which is the larger key.
  Takes [target] ([list Z]) which is the key compared against both.
*)
Lemma lex_ge_trans_right small_key large_key target :
  0 <= SliceOps.lex_compare small_key target ->
  SliceOps.lex_compare small_key large_key <= 0 ->
  0 <= SliceOps.lex_compare large_key target.
Proof.
  intros Hge Hle.
  rewrite SliceOps.lex_compare_antisym in Hge |- *.
  pose proof (SliceOps.lex_compare_trans_le target small_key large_key ltac:(lia) Hle).
  lia.
Qed.

(**
  [lex_gt_trans_right] transfers a strict lower bound from a smaller key to a
  larger key under [SliceOps.lex_compare].

  Takes [small_key] ([list Z]) which is the smaller key.
  Takes [large_key] ([list Z]) which is the larger key.
  Takes [target] ([list Z]) which is the key compared against both.
*)
Lemma lex_gt_trans_right small_key large_key target :
  0 < SliceOps.lex_compare small_key target ->
  SliceOps.lex_compare small_key large_key <= 0 ->
  0 < SliceOps.lex_compare large_key target.
Proof.
  intros Hgt Hle.
  rewrite SliceOps.lex_compare_antisym in Hgt |- *.
  pose proof (SliceOps.lex_compare_trans target small_key large_key ltac:(lia) Hle).
  lia.
Qed.

(**
  [bsearch_step_lt] advances the binary-search lower bound past [mid] when the
  key at [mid] is strictly smaller than [target].

  Takes [key_at] ([Z -> list Z]) which maps an index to its key bytes.
  Takes [count] ([Z]) which is the number of indexed keys.
  Takes [target] ([list Z]) which is the searched key.
  Takes [mid] ([Z]) which is the inspected midpoint index.
*)
Lemma bsearch_step_lt key_at count target mid :
  keys_sorted key_at count ->
  0 <= mid < count ->
  SliceOps.lex_compare (key_at mid) target < 0 ->
  forall idx, 0 <= idx < mid + 1 -> SliceOps.lex_compare (key_at idx) target < 0.
Proof.
  intros Hsorted Hmid Hlt idx Hindex.
  destruct (Z.eq_dec idx mid) as [-> | Hne].
  - exact Hlt.
  - apply (lex_lt_trans_left (key_at idx) (key_at mid) target).
    + apply Hsorted; lia.
    + exact Hlt.
Qed.

(**
  [bsearch_step_ge] lowers the binary-search upper bound to [mid] when the key
  at [mid] is greater than or equal to [target].

  Takes [key_at] ([Z -> list Z]) which maps an index to its key bytes.
  Takes [count] ([Z]) which is the number of indexed keys.
  Takes [target] ([list Z]) which is the searched key.
  Takes [mid] ([Z]) which is the inspected midpoint index.
*)
Lemma bsearch_step_ge key_at count target mid :
  keys_sorted key_at count ->
  0 <= mid < count ->
  0 <= SliceOps.lex_compare (key_at mid) target ->
  forall idx, mid <= idx < count -> 0 <= SliceOps.lex_compare (key_at idx) target.
Proof.
  intros Hsorted Hmid Hge idx Hindex.
  destruct (Z.eq_dec mid idx) as [<- | Hne].
  - exact Hge.
  - apply (lex_ge_trans_right (key_at mid) (key_at idx) target Hge).
    apply Hsorted; lia.
Qed.

(**
  [bsearch_step_gt] lowers the strict upper bound to [mid] when the key at
  [mid] is strictly greater than [target].

  Takes [key_at] ([Z -> list Z]) which maps an index to its key bytes.
  Takes [count] ([Z]) which is the number of indexed keys.
  Takes [target] ([list Z]) which is the searched key.
  Takes [mid] ([Z]) which is the inspected midpoint index.
*)
Lemma bsearch_step_gt key_at count target mid :
  keys_sorted key_at count ->
  0 <= mid < count ->
  0 < SliceOps.lex_compare (key_at mid) target ->
  forall idx, mid <= idx < count -> 0 < SliceOps.lex_compare (key_at idx) target.
Proof.
  intros Hsorted Hmid Hgt idx Hindex.
  destruct (Z.eq_dec mid idx) as [<- | Hne].
  - exact Hgt.
  - apply (lex_gt_trans_right (key_at mid) (key_at idx) target Hgt).
    apply Hsorted; lia.
Qed.

(**
  [bsearch_absent] concludes that [target] does not occur anywhere in
  [[0, count)] when every index below [bound] is strictly smaller and every
  index from [bound] upward is strictly larger.

  Takes [key_at] ([Z -> list Z]) which maps an index to its key bytes.
  Takes [count] ([Z]) which is the number of indexed keys.
  Takes [target] ([list Z]) which is the searched key.
  Takes [bound] ([Z]) which is the partition index between smaller and larger keys.
*)
Lemma bsearch_absent key_at count target bound :
  (forall idx, 0 <= idx < bound -> SliceOps.lex_compare (key_at idx) target < 0) ->
  (forall idx, bound <= idx < count -> 0 < SliceOps.lex_compare (key_at idx) target) ->
  forall idx, 0 <= idx < count -> key_at idx <> target.
Proof.
  intros Hlt Hgt idx Hindex Heq.
  subst target.
  destruct (Z_lt_ge_dec idx bound) as [Hbelow | Habove].
  - exact (SliceOps.lex_compare_lt_irrefl _ (Hlt idx ltac:(lia))).
  - pose proof (Hgt idx ltac:(lia)) as Hstrict.
    rewrite SliceOps.lex_compare_refl in Hstrict.
    lia.
Qed.

(**
  [twp_hseq_assoc] reassociates nested [E.HSeq] statements to the right inside
  a total weakest precondition.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [stmt1] ([E.stmt]) which is the first statement.
  Takes [stmt2] ([E.stmt]) which is the second statement.
  Takes [stmt3] ([E.stmt]) which is the third statement.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma twp_hseq_assoc prog specs ranks level caller_meas invs meas
    stmt1 stmt2 stmt3 post ret_post env heap :
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    (E.HSeq stmt1 (E.HSeq stmt2 stmt3)) post ret_post env heap ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    (E.HSeq (E.HSeq stmt1 stmt2) stmt3) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [twp_if_both] discharges a total weakest precondition on an [E.HIf] statement
  when both branches satisfy the goal regardless of the condition value.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [cond] ([E.expr]) which is the branch condition.
  Takes [then_stmt] ([E.stmt]) which is the true branch.
  Takes [else_stmt] ([E.stmt]) which is the false branch.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma twp_if_both prog specs ranks level caller_meas invs meas
    cond then_stmt else_stmt post ret_post env heap :
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    then_stmt post ret_post env heap ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    else_stmt post ret_post env heap ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    (E.HIf cond then_stmt else_stmt) post ret_post env heap.
Proof.
  intros Hthen Helse.
  cbn [GoEffectsTotal.twp].
  destruct (E.eval_expr prog cond env) as [val |]; [| exact I].
  destruct val; try exact I.
  destruct v; try exact I.
  destruct b; assumption.
Qed.

(**
  [assign4_lookup] characterises local lookups after a successful
  [StringOps4.assign_local] update.

  Takes [name] ([string]) which is the assigned local name.
  Takes [val] ([Memory.mem_value]) which is the assigned value.
  Takes [env] ([E.env]) which is the environment before assignment.
  Takes [env'] ([E.env]) which is the environment after assignment.
  Takes [query] ([string]) which is the looked-up local name.
*)
Lemma assign4_lookup name val env env' query :
  StringOps4.assign_local name val env = Some env' ->
  H.lookup query env' =
    if String.eqb query name then Some val else H.lookup query env.
Proof.
  unfold StringOps4.assign_local.
  intros Hassign.
  destruct (H.lookup name env).
  - destruct (StringOps4.H.same_shape _ _ || StringOps4.reassignable _ _);
      try discriminate Hassign.
    all: injection Hassign as <-.
    all: rewrite GoEffects.lookup_update.
    all: reflexivity.
  - destruct (Memory.value_valid val); try discriminate Hassign.
    all: injection Hassign as <-.
    all: rewrite GoEffects.lookup_update.
    all: reflexivity.
Qed.

(**
  [no_touch] conservatively checks that a straight-line or branching statement
  does not overwrite any local variable listed in [keys].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [keys] ([list string]) which are the protected local names.
  Takes [stmt] ([E.stmt]) which is the statement to inspect.
*)
Fixpoint no_touch (prog : E.program) (keys : list string) (stmt : E.stmt) : bool :=
  match stmt with
  | E.HSkip | E.HReturn _ | E.HBreak | E.HStore _ _ => true
  | E.HAssign name _ | E.HNumeric name _ _ | E.HAllocate name _ | E.HLoad name _ =>
      forallb (fun key => negb (String.eqb key name)) keys
  | E.HSeq first second | E.HIf _ first second =>
      no_touch prog keys first && no_touch prog keys second
  | E.HCall [name] callee _ =>
      match SliceOps.slice_call prog callee with
      | Some _ => forallb (fun key => negb (String.eqb key name)) keys
      | None   => false
      end
  | _ => false
  end.

(**
  [twp_no_touch] proves a total weakest precondition for any statement accepted
  by [no_touch], threading preservation of all local variables in [keys] to the
  normal postcondition.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [keys] ([list string]) which are the protected local names.
  Takes [stmt] ([E.stmt]) which is the statement under proof.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [env] ([E.env]) which is the initial local environment.
  Takes [heap] ([Memory.heap]) which is the initial heap.
*)
Lemma twp_no_touch prog specs ranks level caller_meas invs meas
    keys stmt post env heap :
  no_touch prog keys stmt = true ->
  (forall env' heap',
     (forall key, In key keys -> H.lookup key env' = H.lookup key env) ->
     GoEffects.on_normal post env' heap') ->
  (forall env' heap', GoEffects.on_break post env' heap') ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    stmt post (fun _ _ => True) env heap.
Proof.
  revert post env heap.
  induction stmt;
    cbn [no_touch GoEffectsTotal.twp];
    intros post env heap Hnt Hnorm Hbrk;
    try discriminate.
  - apply Hnorm.
    intros key _.
    reflexivity.
  - unfold GoEffectsExt.prim4.
    match goal with
    | |- context [GoEffectsExt.hexec ?lv ?p0 ?st0 env heap] =>
        destruct (GoEffectsExt.hexec lv p0 st0 env heap)
          as [? env' ? ? ? heap' | ? ? ? | err ? | ? ?] eqn:Hexec;
        try exact I; [| destruct err; exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffectsExt.hexec_env lv p0 st0 env heap _ env' _ _ _ heap' _
                 eq_refl Hexec key);
        cbn;
        apply (proj1 (forallb_forall _ _) Hnt) in Hin;
        rewrite Bool.orb_false_r;
        destruct (String.eqb key _); [discriminate | reflexivity]
    end.
  - apply andb_prop in Hnt as [Hno_touch_first Hno_touch_second].
    apply (IHstmt1 _ _ _ Hno_touch_first).
    + intros env1 heap1 Hkeep_first.
      apply (IHstmt2 _ _ _ Hno_touch_second).
      * intros env2 heap2 Hkeep_second.
        apply Hnorm.
        intros key Hin.
        rewrite (Hkeep_second key Hin), (Hkeep_first key Hin).
        reflexivity.
      * exact Hbrk.
    + exact Hbrk.
  - apply andb_prop in Hnt as [Hno_touch_first Hno_touch_second].
    repeat match goal with
    | |- match ?expr with _ => _ end => destruct expr; try exact I
    end.
    + exact (IHstmt1 _ _ _ Hno_touch_first Hnorm Hbrk).
    + exact (IHstmt2 _ _ _ Hno_touch_second Hnorm Hbrk).
  - exact (Hbrk env heap).
  - match goal with
    | |- match ?expr with _ => _ end => destruct expr; exact I
    end.
  - match type of Hnt with
    | context [match ?ls with _ => _ end] =>
        destruct ls as [| name [| ? ?]]; try discriminate
    end.
    match goal with
    | |- match SliceOps.slice_call prog ?id with _ => _ end =>
        destruct (SliceOps.slice_call prog id) as [op |]; try discriminate
    end.
    match goal with
    | |- match E.eval_values prog ?args env with _ => _ end =>
        destruct (E.eval_values prog args env) as [vals |]; [| exact I]
    end.
    unfold GoEffectsExt.swp5.
    intro gen.
    match goal with
    | |- match SliceOps.eval ?g ?op ?vs heap with _ => _ end =>
        destruct (SliceOps.eval g op vs heap) as [res heap' | |]
    end; try exact I.
    match goal with
    | |- context [GoEffectsExt.w_results ?lv ?ns ?rs env] =>
        destruct (GoEffectsExt.w_results lv ns rs env) as [env' |] eqn:Hwrite;
        [| exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffectsExt.agree_w_results _ _ _ _ _ Hwrite key);
        cbn;
        apply (proj1 (forallb_forall _ _) Hnt) in Hin;
        rewrite Bool.orb_false_r;
        destruct (String.eqb key name); [discriminate | reflexivity]
    end.
  - unfold GoEffects.prim.
    match goal with
    | |- context [H.execute ?p0 ?st0 env [] [] [] heap] =>
        destruct (H.execute p0 st0 env [] [] [] heap)
          as [? env' ? ? ? heap' | ? ? ? | err ? | ? ?] eqn:Hexec;
        try exact I; [| destruct err; exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffects.execute_env p0 st0 env heap _ env' _ _ _ heap' _
                 eq_refl Hexec key);
        cbn;
        apply (proj1 (forallb_forall _ _) Hnt) in Hin;
        rewrite Bool.orb_false_r;
        destruct (String.eqb key _); [discriminate | reflexivity]
    end.
  - unfold GoEffectsExt.prim4.
    match goal with
    | |- context [GoEffectsExt.hexec ?lv ?p0 ?st0 env heap] =>
        destruct (GoEffectsExt.hexec lv p0 st0 env heap)
          as [? env' ? ? ? heap' | ? ? ? | err ? | ? ?] eqn:Hexec;
        try exact I; [| destruct err; exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffectsExt.hexec_env lv p0 st0 env heap _ env' _ _ _ heap' _
                 eq_refl Hexec key);
        cbn;
        apply (proj1 (forallb_forall _ _) Hnt) in Hin;
        rewrite Bool.orb_false_r;
        destruct (String.eqb key _); [discriminate | reflexivity]
    end.
  - unfold GoEffects.prim.
    match goal with
    | |- context [H.execute ?p0 ?st0 env [] [] [] heap] =>
        destruct (H.execute p0 st0 env [] [] [] heap)
          as [? env' ? ? ? heap' | ? ? ? | err ? | ? ?] eqn:Hexec;
        try exact I; [| destruct err; exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffects.execute_env p0 st0 env heap _ env' _ _ _ heap' _
                 eq_refl Hexec key);
        reflexivity
    end.
  - match goal with
    | |- match E.eval_values prog ?args env with _ => _ end =>
        destruct (E.eval_values prog args env) as [vals |]; [| exact I]
    end.
    match goal with
    | |- match Numeric.eval ?op ?vs with _ => _ end =>
        destruct (Numeric.eval op vs); try exact I
    end.
    match goal with
    | |- context [H.assign_local ?nm ?val env] =>
        destruct (H.assign_local nm val env) as [env' |] eqn:Hassign;
        [| exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffects.agree_assign _ _ _ _ Hassign key);
        cbn;
        apply (proj1 (forallb_forall _ _) Hnt) in Hin;
        rewrite Bool.orb_false_r;
        destruct (String.eqb key nm); [discriminate | reflexivity]
    end.
Qed.

(**
  [nth_error_snoc] retrieves the newly appended element at the end of a list.

  Takes [A] ([Type]) which is the list element type.
  Takes [heap] ([list A]) which is the prefix list.
  Takes [obj] ([A]) which is the appended element.
*)
Lemma nth_error_snoc {A} (heap : list A) (obj : A) :
  nth_error (heap ++ [obj])%list (List.length heap) = Some obj.
Proof.
  rewrite nth_error_app2, Nat.sub_diag by lia.
  reflexivity.
Qed.

(**
  [put_nth_snoc] overwrites the newly appended element at the end of a list.

  Takes [A] ([Type]) which is the list element type.
  Takes [heap] ([list A]) which is the prefix list.
  Takes [obj] ([A]) which is the previous tail element.
  Takes [obj'] ([A]) which is the replacement tail element.
*)
Lemma put_nth_snoc {A} (heap : list A) (obj obj' : A) :
  Memory.put_nth (List.length heap) obj' (heap ++ [obj])%list =
  Some (heap ++ [obj'])%list.
Proof.
  induction heap as [| head tail IH]; cbn.
  - reflexivity.
  - rewrite IH.
    reflexivity.
Qed.

(**
  [contents_snoc_record] shows that appending a record object to the heap does
  not change [SliceOps.contents] for any block index.

  Takes [heap] ([Memory.heap]) which is the heap before allocation.
  Takes [ty] ([Memory.mem_type]) which is the allocated record type.
  Takes [fields] ([list (string * Memory.mem_value)]) which are the record fields.
  Takes [block] ([option nat]) which is the queried slice block index.
*)
Lemma contents_snoc_record heap ty fields block :
  SliceOps.contents
    (heap ++ [Memory.Object ty (Memory.RecordValue fields)])%list block =
  SliceOps.contents heap block.
Proof.
  destruct block as [block |]; [| reflexivity].
  destruct (Nat.lt_trichotomy block (List.length heap)) as [Hlt | [-> | Hgt]].
  - apply SliceOps.contents_app_lt.
    exact Hlt.
  - unfold SliceOps.contents.
    rewrite nth_error_snoc.
    rewrite (proj2 (nth_error_None heap (List.length heap)) ltac:(lia)).
    reflexivity.
  - replace block with (List.length heap + (block - List.length heap))%nat by lia.
    unfold SliceOps.contents.
    rewrite nth_error_app2 by lia.
    replace (List.length heap + (block - List.length heap) - List.length heap)%nat
      with (block - List.length heap)%nat by lia.
    rewrite (proj2 (nth_error_None heap
               (List.length heap + (block - List.length heap))) ltac:(lia)).
    destruct (block - List.length heap)%nat as [| [| rem]] eqn:Hdiff.
    + lia.
    + reflexivity.
    + reflexivity.
Qed.
