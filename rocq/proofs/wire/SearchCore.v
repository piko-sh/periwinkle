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
From Proofs.proofs.wire Require Import SearchHelpers.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [owned_or_nil] states that a byte-slice value is well-formed in [heap] and is
  either [nil] or an owned slice header backed by a heap block.

  Takes [heap] ([Memory.heap]) which holds the backing slice blocks.
  Takes [slice_val] ([Memory.mem_value]) which is the byte-slice value.
*)
Definition owned_or_nil (heap : Memory.heap) (slice_val : Memory.mem_value) : Prop :=
  byte_slice_ok heap slice_val /\
  (slice_val = Memory.InterfaceValue None \/
   exists block offset length capacity,
     slice_val = SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)).

(**
  [owned_or_nil_nil] shows that the [nil] interface value always satisfies
  [owned_or_nil].

  Takes [heap] ([Memory.heap]) which is any sequential heap.
*)
Lemma owned_or_nil_nil heap :
  owned_or_nil heap (Memory.InterfaceValue None).
Proof.
  split.
  - unfold byte_slice_ok.
    split; [reflexivity |].
    split; [cbn; lia |].
    split; [unfold Core.int64_half; cbn; lia |].
    split; [cbn; lia |].
    constructor.
  - left.
    reflexivity.
Qed.

(**
  [owned_or_nil_contents] preserves [owned_or_nil] across any heap transition
  that leaves [SliceOps.contents] unchanged for every block.

  Takes [heap] ([Memory.heap]) which is the initial heap.
  Takes [heap'] ([Memory.heap]) which is the updated heap.
  Takes [slice_val] ([Memory.mem_value]) which is the byte-slice value.
*)
Lemma owned_or_nil_contents heap heap' slice_val :
  (forall block, SliceOps.contents heap' block = SliceOps.contents heap block) ->
  owned_or_nil heap slice_val ->
  owned_or_nil heap' slice_val.
Proof.
  intros Hsame [Hok Hshape].
  split.
  - unfold byte_slice_ok in *.
    rewrite Hsame.
    exact Hok.
  - exact Hshape.
Qed.

(**
  [elements_length_eq] proves that the list length of [SliceOps.elements]
  equals the header length of a well-formed byte slice.

  Takes [heap] ([Memory.heap]) which holds the backing slice blocks.
  Takes [slice_val] ([Memory.mem_value]) which is the byte-slice value.
*)
Lemma elements_length_eq heap slice_val :
  byte_slice_ok heap slice_val ->
  List.length (SliceOps.elements heap (SliceOps.hdr_raw slice_val)) =
  SliceOps.len (SliceOps.hdr_raw slice_val).
Proof.
  intros (_ & Hle & _ & Hcapacity & _).
  unfold SliceOps.elements, SliceOps.segment.
  rewrite length_firstn, length_skipn.
  lia.
Qed.

(**
  [segment_sub] collapses a nested sub-segment extraction into a single segment
  at the combined offset.

  Takes [outer_off] ([nat]) which is the outer segment offset.
  Takes [outer_len] ([nat]) which is the outer segment length.
  Takes [inner_off] ([nat]) which is the inner sub-segment offset.
  Takes [inner_len] ([nat]) which is the inner sub-segment length.
  Takes [elems] ([list Z]) which is the backing element list.
*)
Lemma segment_sub outer_off outer_len inner_off inner_len elems :
  (inner_off + inner_len <= outer_len)%nat ->
  SliceOps.segment (outer_off + inner_off) inner_len elems =
  SliceOps.segment inner_off inner_len (SliceOps.segment outer_off outer_len elems).
Proof.
  intros Hfit.
  unfold SliceOps.segment.
  rewrite skipn_firstn_comm, skipn_skipn, firstn_firstn, Nat.min_l by lia.
  replace (inner_off + outer_off)%nat with (outer_off + inner_off)%nat by lia.
  reflexivity.
Qed.

(**
  [hdr_raw_value_of_reslice] extracts the header fields of a resliced non-empty
  slice without destructing its backing block index.

  Takes [heap] ([Memory.heap]) which holds the backing slice blocks.
  Takes [hdr] ([SliceOps.hdr]) which is the source slice header.
  Takes [lo] ([nat]) which is the new inclusive start offset.
  Takes [hi] ([nat]) which is the new exclusive end offset.
  Takes [mx] ([nat]) which is the new capacity bound.
*)
Lemma hdr_raw_value_of_reslice heap hdr lo hi mx :
  (SliceOps.len hdr <= SliceOps.cap hdr)%nat ->
  (SliceOps.off hdr + SliceOps.cap hdr <=
   List.length (SliceOps.contents heap (SliceOps.blk hdr)))%nat ->
  (0 < SliceOps.len hdr)%nat ->
  SliceOps.hdr_raw (SliceOps.value_of (SliceOps.reslice hdr lo hi mx)) =
  SliceOps.Hdr (SliceOps.blk hdr) (SliceOps.off hdr + lo) (hi - lo) (mx - lo).
Proof.
  intros Hle Hcapacity Hpos.
  destruct hdr as [[block |] off len cap]; cbn in *.
  - apply hdr_raw_val.
  - lia.
Qed.

(**
  [hdr_raw_value_of_reslice_some] unfolds [SliceOps.hdr_raw] after reboxing a
  resliced header whose backing block is [Some block].

  Takes [hdr] ([SliceOps.hdr]) which is the source slice header.
  Takes [block] ([nat]) which is the non-nil backing block identifier.
  Takes [lo] ([nat]) which is the reslice start index.
  Takes [hi] ([nat]) which is the reslice end index.
  Takes [mx] ([nat]) which is the reslice capacity bound.
*)
Lemma hdr_raw_value_of_reslice_some hdr block lo hi mx :
  SliceOps.blk hdr = Some block ->
  SliceOps.hdr_raw (SliceOps.value_of (SliceOps.reslice hdr lo hi mx)) =
  SliceOps.Hdr (Some block) (SliceOps.off hdr + lo) (hi - lo) (mx - lo).
Proof.
  destruct hdr as [[b |] off len cap]; cbn; intro Hblk; [| discriminate].
  injection Hblk as ->.
  apply hdr_raw_val.
Qed.

(**
  [hdr_raw_value_of_reslice_none] shows that reboxing a resliced nil header
  yields the zero nil header.

  Takes [hdr] ([SliceOps.hdr]) which is the nil source slice header.
  Takes [lo] ([nat]) which is the reslice start index.
  Takes [hi] ([nat]) which is the reslice end index.
  Takes [mx] ([nat]) which is the reslice capacity bound.
*)
Lemma hdr_raw_value_of_reslice_none hdr lo hi mx :
  SliceOps.blk hdr = None ->
  SliceOps.hdr_raw (SliceOps.value_of (SliceOps.reslice hdr lo hi mx)) =
  SliceOps.Hdr None 0 0 0.
Proof.
  destruct hdr as [[b |] off len cap]; cbn; intro Hblk; [discriminate | reflexivity].
Qed.

(**
  [len_hdr_raw_value_of_reslice] proves that the length of a reboxed reslice
  header equals [hi - lo] for both nil and backed headers.

  Takes [heap] ([Memory.heap]) which stores the backing slice buffer.
  Takes [hdr] ([SliceOps.hdr]) which is the source slice header.
  Takes [lo] ([nat]) which is the reslice start index.
  Takes [hi] ([nat]) which is the reslice end index.
  Takes [mx] ([nat]) which is the reslice capacity bound.
*)
Lemma len_hdr_raw_value_of_reslice heap hdr lo hi mx :
  (SliceOps.len hdr <= SliceOps.cap hdr)%nat ->
  (SliceOps.off hdr + SliceOps.cap hdr <=
   List.length (SliceOps.contents heap (SliceOps.blk hdr)))%nat ->
  (lo <= hi <= SliceOps.len hdr)%nat ->
  SliceOps.len (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.reslice hdr lo hi mx))) =
  (hi - lo)%nat.
Proof.
  intros Hle Hcapacity Hlohi.
  destruct hdr as [[b |] off len cap];
    cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap SliceOps.reslice] in *.
  - rewrite hdr_raw_val; reflexivity.
  - cbn in *; lia.
Qed.

(**
  [owned_or_nil_reslice] proves that a three-index reslice [slice_val[start:stop:stop]]
  preserves [owned_or_nil], sets length equal to capacity, and extracts the
  corresponding element sub-segment.

  Takes [heap] ([Memory.heap]) which holds the backing slice blocks.
  Takes [slice_val] ([Memory.mem_value]) which is the source byte slice.
  Takes [start] ([Z]) which is the inclusive start index.
  Takes [stop] ([Z]) which is the exclusive end index and capacity bound.
*)
Lemma owned_or_nil_reslice heap slice_val start stop :
  owned_or_nil heap slice_val ->
  0 <= start <= stop ->
  stop <= Z.of_nat (SliceOps.len (SliceOps.hdr_raw slice_val)) ->
  let slice_val' :=
    SliceOps.value_of
      (SliceOps.reslice (SliceOps.hdr_raw slice_val)
         (Z.to_nat start) (Z.to_nat stop) (Z.to_nat stop)) in
  owned_or_nil heap slice_val' /\
  SliceOps.len (SliceOps.hdr_raw slice_val') =
    SliceOps.cap (SliceOps.hdr_raw slice_val') /\
  SliceOps.elements heap (SliceOps.hdr_raw slice_val') =
    SliceOps.segment (Z.to_nat start) (Z.to_nat (stop - start))
      (SliceOps.elements heap (SliceOps.hdr_raw slice_val)).
Proof.
  intros [(Htyped & Hle & Hlt & Hcapacity & Hein) Hshape] Hbounds Hstop.
  subst.
  destruct Hshape as [-> | (block & offset & length & capacity & ->)].
  - assert (Hstart_zero : Z.to_nat start = 0%nat) by (cbn in Hstop; lia).
    assert (Hstop_zero : Z.to_nat stop = 0%nat) by (cbn in Hstop; lia).
    cbn [SliceOps.reslice SliceOps.hdr_raw SliceOps.blk SliceOps.off
         SliceOps.len SliceOps.cap SliceOps.value_of].
    split; [apply owned_or_nil_nil |].
    split; [reflexivity |].
    unfold SliceOps.elements, SliceOps.segment.
    cbn.
    rewrite skipn_nil, firstn_nil.
    reflexivity.
  - rewrite hdr_raw_val in Hle, Hlt, Hcapacity, Hein, Hstop |- *.
    cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap] in *.
    unfold SliceOps.reslice.
    cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
    split.
    + split.
      * unfold byte_slice_ok.
        rewrite hdr_raw_val.
        cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
        split; [apply SliceOps.value_of_typed |].
        split; [lia |].
        split; [lia |].
        split; [lia |].
        exact Hein.
      * right.
        eexists _, _, _, _.
        reflexivity.
    + split.
      * rewrite hdr_raw_val.
        cbn.
        lia.
      * unfold SliceOps.elements.
        rewrite hdr_raw_val.
        cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
        replace (Z.to_nat stop - Z.to_nat start)%nat
          with (Z.to_nat (stop - start)) by lia.
        apply segment_sub.
        lia.
Qed.

(**
  [nth_error_app_some] preserves existing [nth_error] lookups when appending
  new objects to the end of a heap list.

  Takes [A] ([Type]) which is the list element type.
  Takes [heap] ([list A]) which is the original heap list.
  Takes [extra] ([list A]) which are the appended objects.
  Takes [index] ([nat]) which is the looked-up slot index.
  Takes [obj] ([A]) which is the existing object at [index].
*)
Lemma nth_error_app_some {A} (heap extra : list A) index obj :
  nth_error heap index = Some obj ->
  nth_error (heap ++ extra)%list index = Some obj.
Proof.
  intros Hnth.
  rewrite nth_error_app1 by (apply nth_error_Some; rewrite Hnth; discriminate).
  exact Hnth.
Qed.

(**
  [own_owned_or_nil] evaluates [#slice.own] on an [owned_or_nil] byte slice,
  preserving elements, slice contents, and existing heap slots.

  Takes [gen] ([SliceOps.gen]) which is the slice operation generator state.
  Takes [heap] ([Memory.heap]) which is the pre-call heap.
  Takes [slice_val] ([Memory.mem_value]) which is the byte slice value.
*)
Lemma own_owned_or_nil gen heap slice_val :
  owned_or_nil heap slice_val ->
  exists slice_val' heap',
    SliceOps.eval gen SliceOps.Own [slice_val] heap =
      SliceOps.Values [slice_val'] heap' /\
    owned_or_nil heap' slice_val' /\
    SliceOps.elements heap' (SliceOps.hdr_raw slice_val') =
      SliceOps.elements heap (SliceOps.hdr_raw slice_val) /\
    (forall block, SliceOps.contents heap' block = SliceOps.contents heap block) /\
    (forall index obj, nth_error heap index = Some obj ->
       nth_error heap' index = Some obj).
Proof.
  intros [(Htyped & Hle & Hlt & Hcapacity & Hein) Hshape].
  destruct Hshape as [-> | (block & offset & length & capacity & ->)].
  - set (heap' := (heap ++ [SliceOps.block []])%list).
    assert (Hsame : forall block,
              SliceOps.contents heap' block = SliceOps.contents heap block).
    {
      intros [block |]; [| reflexivity].
      destruct (Nat.lt_trichotomy block (List.length heap))
        as [Hblock_before_heap | [-> | Hgt]].
      - apply SliceOps.contents_app_lt.
        exact Hblock_before_heap.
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
    + split.
      * unfold byte_slice_ok.
        rewrite hdr_raw_val.
        cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
        split; [apply SliceOps.value_of_typed |].
        split; [lia |].
        split; [unfold Core.int64_half; lia |].
        split; [lia |].
        unfold heap'.
        rewrite SliceOps.contents_block_at.
        constructor.
      * right.
        eexists _, _, _, _.
        reflexivity.
    + split.
      * unfold SliceOps.elements, SliceOps.segment.
        rewrite hdr_raw_val.
        cbn.
        reflexivity.
      * split; [exact Hsame |].
        intros index obj Hnth.
        apply nth_error_app_some.
        exact Hnth.
  - rewrite hdr_raw_val in Hle, Hlt, Hcapacity, Hein.
    cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap] in *.
    assert (Hopt : SliceOps.hdr_opt
                     (SliceOps.value_of
                        (SliceOps.Hdr (Some block) offset length capacity)) =
                   Some (block, offset, length, capacity)).
    {
      unfold SliceOps.value_of, SliceOps.hdr_opt.
      cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
      rewrite String.eqb_refl.
      rewrite (proj2 (Z.leb_le (Z.of_nat length) (Z.of_nat capacity)) ltac:(lia)).
      rewrite (proj2 (Z.ltb_lt (Z.of_nat capacity) Core.int64_half) Hlt).
      reflexivity.
    }
    exists (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)), heap.
    unfold SliceOps.eval.
    rewrite Hopt.
    split; [reflexivity |].
    split.
    + split.
      * unfold byte_slice_ok.
        rewrite hdr_raw_val.
        cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
        split; [apply SliceOps.value_of_typed |].
        split; [exact Hle |].
        split; [exact Hlt |].
        split; [exact Hcapacity |].
        exact Hein.
      * right.
        eexists _, _, _, _.
        reflexivity.
    + split; [reflexivity |].
      split; [reflexivity |].
      auto.
Qed.

(**
  [own_entry_to_owned] evaluates [#slice.own] on an entry byte slice and
  establishes [owned_or_nil] together with view and heap preservation.

  Takes [gen] ([SliceOps.gen]) which is the slice operation generator state.
  Takes [heap] ([Memory.heap]) which is the entry heap.
  Takes [slice_val] ([Memory.mem_value]) which is the entry byte slice value.
*)
Lemma own_entry_to_owned gen heap slice_val :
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
    owned_or_nil heap' slice_val' /\
    SliceOps.elements heap' (SliceOps.hdr_raw slice_val') =
      SliceOps.hview heap slice_val /\
    (forall block, SliceOps.contents heap' block = SliceOps.contents heap block) /\
    (forall index obj, nth_error heap index = Some obj ->
       nth_error heap' index = Some obj).
Proof.
  intros Hreg Hin.
  unfold SliceOps.eval, SliceOps.hin in *.
  destruct Hreg as [(block & offset & length & capacity & Hhdr & Hcapacity & _ & Hle & Hlt)
                   | [Hhdr Hnil]].
  - rewrite Hhdr in *.
    exists (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)), heap.
    split; [reflexivity |].
    split.
    + split.
      * unfold byte_slice_ok.
        rewrite hdr_raw_val.
        cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
        split; [apply SliceOps.value_of_typed |].
        split; [exact Hle |].
        split; [exact Hlt |].
        split; [exact Hcapacity |].
        exact Hin.
      * right.
        eexists _, _, _, _.
        reflexivity.
    + split.
      * unfold SliceOps.elements.
        rewrite hdr_raw_val.
        rewrite (SliceOps.hview_hdr heap slice_val block offset length capacity Hhdr).
        cbn [SliceOps.blk SliceOps.off SliceOps.len].
        symmetry.
        apply SliceOps.window_segment.
        lia.
      * split; [reflexivity |].
        auto.
  - rewrite Hhdr in *.
    subst slice_val.
    destruct (own_owned_or_nil gen heap (Memory.InterfaceValue None)
                (owned_or_nil_nil heap))
      as (slice_val' & heap' & Heval & Hon & Helems & Hsame & Hnth).
    exists slice_val', heap'.
    split; [exact Heval |].
    split; [exact Hon |].
    split; [rewrite Helems; reflexivity |].
    split; [exact Hsame |].
    exact Hnth.
Qed.

(**
  [lex_compare_range] bounds the result of [SliceOps.lex_compare] between [-1]
  and [1] inclusive.

  Takes [left_bytes] ([list Z]) which is the left byte sequence.
  Takes [right_bytes] ([list Z]) which is the right byte sequence.
*)
Lemma lex_compare_range left_bytes right_bytes :
  -1 <= SliceOps.lex_compare left_bytes right_bytes <= 1.
Proof.
  exact (SliceOps.lex_compare_bounds left_bytes right_bytes).
Qed.

(**
  [wp_hskip_step] unfolds one [E.HSkip] statement inside [GoEffectsExt.wp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strict stuckness checking.
  Takes [level] ([nat]) which is the operational semantics level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma wp_hskip_step prog specs panic_post strict level invs post ret_post env heap :
  GoEffects.on_normal post env heap ->
  GoEffectsExt.wp prog specs panic_post strict level invs E.HSkip post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [wp_hbreak_step] unfolds one [E.HBreak] statement inside [GoEffectsExt.wp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strict stuckness checking.
  Takes [level] ([nat]) which is the operational semantics level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma wp_hbreak_step prog specs panic_post strict level invs post ret_post env heap :
  GoEffects.on_break post env heap ->
  GoEffectsExt.wp prog specs panic_post strict level invs E.HBreak post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [wp_hreturn_step] unfolds one [E.HReturn] statement inside [GoEffectsExt.wp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strict stuckness checking.
  Takes [level] ([nat]) which is the operational semantics level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [results] ([list E.expr]) which are the return expressions.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma wp_hreturn_step prog specs panic_post strict level invs results post ret_post env heap :
  match E.eval_values prog results env with
  | Some vals => ret_post vals heap
  | None      => GoEffects.stuck strict
  end ->
  GoEffectsExt.wp prog specs panic_post strict level invs
    (E.HReturn results) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [wp_hassign_step] unfolds one [E.HAssign] statement inside [GoEffectsExt.wp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strict stuckness checking.
  Takes [level] ([nat]) which is the operational semantics level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [name] ([string]) which is the target local name.
  Takes [rhs] ([E.expr]) which is the right-hand side expression.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma wp_hassign_step prog specs panic_post strict level invs name rhs post ret_post env heap :
  GoEffectsExt.prim4 prog panic_post strict level
    (H.HAssign name (E.lower_expr prog env rhs)) post env heap ->
  GoEffectsExt.wp prog specs panic_post strict level invs
    (E.HAssign name rhs) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [wp_hseq_step] unfolds one [E.HSeq] statement inside [GoEffectsExt.wp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strict stuckness checking.
  Takes [level] ([nat]) which is the operational semantics level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [stmt1] ([E.stmt]) which is the first statement.
  Takes [stmt2] ([E.stmt]) which is the second statement.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma wp_hseq_step prog specs panic_post strict level invs
    stmt1 stmt2 post ret_post env heap :
  GoEffectsExt.wp prog specs panic_post strict level invs stmt1
    (GoEffects.Posts
       (fun env' heap' =>
          GoEffectsExt.wp prog specs panic_post strict level invs
            stmt2 post ret_post env' heap')
       (GoEffects.on_break post)
       (GoEffects.on_continue post))
    ret_post env heap ->
  GoEffectsExt.wp prog specs panic_post strict level invs
    (E.HSeq stmt1 stmt2) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [wp_hif_step] unfolds one [E.HIf] statement inside [GoEffectsExt.wp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strict stuckness checking.
  Takes [level] ([nat]) which is the operational semantics level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [cond] ([E.expr]) which is the branch condition.
  Takes [then_stmt] ([E.stmt]) which is the true branch.
  Takes [else_stmt] ([E.stmt]) which is the false branch.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma wp_hif_step prog specs panic_post strict level invs
    cond then_stmt else_stmt post ret_post env heap :
  match E.eval_expr prog cond env with
  | Some (Memory.Leaf (Core.VBool true))  =>
      GoEffectsExt.wp prog specs panic_post strict level invs
        then_stmt post ret_post env heap
  | Some (Memory.Leaf (Core.VBool false)) =>
      GoEffectsExt.wp prog specs panic_post strict level invs
        else_stmt post ret_post env heap
  | _                                     => GoEffects.stuck strict
  end ->
  GoEffectsExt.wp prog specs panic_post strict level invs
    (E.HIf cond then_stmt else_stmt) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [wp_hfor_step] unfolds one [E.HFor] loop inside [GoEffectsExt.wp] using its
  registered loop invariant.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strict stuckness checking.
  Takes [level] ([nat]) which is the operational semantics level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [cond] ([E.expr]) which is the loop condition.
  Takes [body] ([E.stmt]) which is the loop body.
  Takes [step] ([E.stmt]) which is the post-iteration statement.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma wp_hfor_step prog specs panic_post strict level invs
    cond body step post ret_post env heap :
  let inv := GoEffects.inv_lookup invs (E.HFor cond body step) in
  inv env heap /\
  (forall env' heap',
     inv env' heap' ->
     GoEffects.agree (GoEffects.assigned (E.HFor cond body step)) env env' ->
     match E.eval_expr prog cond env' with
     | Some (Memory.Leaf (Core.VBool true))  =>
         GoEffectsExt.wp prog specs panic_post strict level invs body
           (GoEffects.Posts
              (GoEffectsExt.wp prog specs panic_post strict level invs step
                 (GoEffects.Posts inv (GoEffects.on_normal post) (fun _ _ => False))
                 ret_post)
              (GoEffects.on_normal post)
              (GoEffectsExt.wp prog specs panic_post strict level invs step
                 (GoEffects.Posts inv (GoEffects.on_normal post) (fun _ _ => False))
                 ret_post))
           ret_post env' heap'
     | Some (Memory.Leaf (Core.VBool false)) =>
         GoEffects.on_normal post env' heap'
     | _                                     => GoEffects.stuck strict
     end) ->
  GoEffectsExt.wp prog specs panic_post strict level invs
    (E.HFor cond body step) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [lookup_split_model] is the pure functional model of [lookupSplitSlabBytes]
  for both 16-bit and 32-bit split string-slab offset tables.

  Takes [offsets] ([list Z]) which holds the encoded offset table bytes.
  Takes [data] ([list Z]) which holds the concatenated string payload bytes.
  Takes [count] ([Z]) which is the number of entries in the slab.
  Takes [reference] ([Z]) which is the 1-based string reference.
  Takes [offsets16] ([bool]) which selects 16-bit offsets when [true].
*)
Definition lookup_split_model
    (offsets data : list Z) (count reference : Z) (offsets16 : bool) : list Z :=
  if (reference =? 0) || (count <? reference) then
    []
  else if offsets16 then
    let pos := (reference - 1) * 2 in
    if Z.of_nat (List.length offsets) <? pos + 4 then
      []
    else
      let pair :=
        SliceOps.decode_le SliceOps.EW32
          (SliceOps.take_bytes 4 (SliceOps.segment (Z.to_nat pos) 4 offsets)) in
      let start := Z.land pair 65535 in
      let stop := Z.shiftr pair 16 in
      if (stop <? start) || (Z.of_nat (List.length data) <? stop) then
        []
      else
        SliceOps.segment (Z.to_nat start) (Z.to_nat (stop - start)) data
  else
    let pos := (reference - 1) * 4 in
    if Z.of_nat (List.length offsets) <? pos + 8 then
      []
    else
      let pair :=
        SliceOps.decode_le SliceOps.EW64
          (SliceOps.take_bytes 8 (SliceOps.segment (Z.to_nat pos) 8 offsets)) in
      let start := Z.land pair 4294967295 in
      let stop := Z.shiftr pair 32 in
      if (stop <? start) || (Z.of_nat (List.length data) <? stop) then
        []
      else
        SliceOps.segment (Z.to_nat start) (Z.to_nat (stop - start)) data.

(**
  [string_key_at_model] is the pure functional model of [stringKeyBytesAt],
  resolving an optional reference vector and decoding the indexed key string.

  Takes [buf] ([list Z]) which holds the wire frame buffer bytes.
  Takes [offsets] ([list Z]) which holds the string slab offset table bytes.
  Takes [data] ([list Z]) which holds the string slab data bytes.
  Takes [sec_off] ([Z]) which is the record section byte offset.
  Takes [sec_stride] ([Z]) which is the record section stride in bytes.
  Takes [ref_off] ([Z]) which is the optional reference vector byte offset.
  Takes [start] ([Z]) which is the starting logical entry index.
  Takes [count] ([Z]) which is the number of entries in the search window.
  Takes [key_off] ([Z]) which is the key reference field offset within a record.
  Takes [str_count] ([Z]) which is the number of entries in the string slab.
  Takes [ref_present] ([bool]) which is [true] when a reference vector is active.
  Takes [offsets16] ([bool]) which selects 16-bit string offsets when [true].
  Takes [pos] ([Z]) which is the 0-based position within the search window.
*)
Definition string_key_at_model
    (buf offsets data : list Z)
    (sec_off sec_stride ref_off start count key_off str_count : Z)
    (ref_present offsets16 : bool) (pos : Z) : list Z :=
  if (pos <? 0) || (count <=? pos) || (sec_stride <? key_off + 4) then
    []
  else
    let row_opt :=
      if ref_present then
        let ref_pos := ref_off + (start + pos) * 4 in
        if Z.of_nat (List.length buf) <? ref_pos + 4 then
          None
        else
          let ref_val :=
            SliceOps.decode_le SliceOps.EW32
              (SliceOps.take_bytes 4 (SliceOps.segment (Z.to_nat ref_pos) 4 buf)) in
          if ref_val =? 0 then None else Some (ref_val - 1)
      else
        let row_val := start + pos in
        if 4294967295 <? row_val then None else Some row_val in
    match row_opt with
    | None     => []
    | Some row =>
        let key_pos := sec_off + row * sec_stride + key_off in
        if Z.of_nat (List.length buf) <? key_pos + 4 then
          []
        else
          let key_ref :=
            SliceOps.decode_le SliceOps.EW32
              (SliceOps.take_bytes 4 (SliceOps.segment (Z.to_nat key_pos) 4 buf)) in
          lookup_split_model offsets data str_count key_ref offsets16
    end.

(**
  [internal_lookup_spec] is the shared internal callee specification for
  [lookupSplitSlabBytes], relating its return slice to [lookup_split_model].
*)
Definition internal_lookup_spec : GoEffects.spec :=
  GoEffects.HSpec
    (fun args heap =>
       exists offsets_val data_val count reference offsets16,
         H.lookup "offsets" args = Some offsets_val /\
         H.lookup "data" args = Some data_val /\
         H.lookup "count" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 count)) /\
         H.lookup "reference" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 reference)) /\
         H.lookup "offsets16" args = Some (Memory.Leaf (Core.VBool offsets16)) /\
         owned_or_nil heap offsets_val /\
         owned_or_nil heap data_val /\
         0 <= count < 4294967296 /\
         0 <= reference < 4294967296)
    (fun args heap results heap' =>
       forall offsets_val data_val count reference offsets16,
         H.lookup "offsets" args = Some offsets_val ->
         H.lookup "data" args = Some data_val ->
         H.lookup "count" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 count)) ->
         H.lookup "reference" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 reference)) ->
         H.lookup "offsets16" args = Some (Memory.Leaf (Core.VBool offsets16)) ->
         exists ret_val,
           results = [ret_val] /\
           owned_or_nil heap' ret_val /\
           SliceOps.len (SliceOps.hdr_raw ret_val) =
             SliceOps.cap (SliceOps.hdr_raw ret_val) /\
           SliceOps.elements heap' (SliceOps.hdr_raw ret_val) =
             lookup_split_model
               (SliceOps.elements heap (SliceOps.hdr_raw offsets_val))
               (SliceOps.elements heap (SliceOps.hdr_raw data_val))
               count reference offsets16 /\
           (forall block,
              SliceOps.contents heap' block = SliceOps.contents heap block) /\
           (forall index obj,
              nth_error heap index = Some obj ->
              nth_error heap' index = Some obj)).

(**
  [internal_key_at_spec] is the shared internal callee specification for
  [stringKeyBytesAt], relating its return slice to [string_key_at_model].
*)
Definition internal_key_at_spec : GoEffects.spec :=
  GoEffects.HSpec
    (fun args heap =>
       exists buf_val offsets_val data_val
              sec_off sec_bytes sec_cnt sec_stride sec_pres sec_flags
              ref_off ref_bytes ref_cnt ref_stride ref_pres ref_flags
              start count key_off str_count offsets16 pos,
         H.lookup "index.Buffer" args = Some buf_val /\
         H.lookup "index.StringOffsets" args = Some offsets_val /\
         H.lookup "index.StringData" args = Some data_val /\
         H.lookup "index.Section.Offset" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 sec_off)) /\
         H.lookup "index.Section.ByteLength" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 sec_bytes)) /\
         H.lookup "index.Section.Count" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 sec_cnt)) /\
         H.lookup "index.Section.Stride" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 sec_stride)) /\
         H.lookup "index.Section.Present" args =
           Some (Memory.Leaf (Core.VBool sec_pres)) /\
         H.lookup "index.Section.Flags" args =
           Some (Memory.Leaf (Core.VInt sec_flags)) /\
         H.lookup "index.RefVector.Offset" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 ref_off)) /\
         H.lookup "index.RefVector.ByteLength" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 ref_bytes)) /\
         H.lookup "index.RefVector.Count" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 ref_cnt)) /\
         H.lookup "index.RefVector.Stride" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 ref_stride)) /\
         H.lookup "index.RefVector.Present" args =
           Some (Memory.Leaf (Core.VBool ref_pres)) /\
         H.lookup "index.RefVector.Flags" args =
           Some (Memory.Leaf (Core.VInt ref_flags)) /\
         H.lookup "index.Start" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 start)) /\
         H.lookup "index.Count" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 count)) /\
         H.lookup "index.KeyOffset" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 key_off)) /\
         H.lookup "index.StringCount" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 str_count)) /\
         H.lookup "index.Offsets16" args =
           Some (Memory.Leaf (Core.VBool offsets16)) /\
         H.lookup "position" args = Some (Memory.Leaf (Core.VInt pos)) /\
         owned_or_nil heap buf_val /\
         owned_or_nil heap offsets_val /\
         owned_or_nil heap data_val /\
         0 <= sec_off < 4294967296 /\
         0 <= sec_bytes < 4294967296 /\
         0 <= sec_cnt < 4294967296 /\
         0 <= sec_stride < 4294967296 /\
         0 <= ref_off < 4294967296 /\
         0 <= ref_bytes < 4294967296 /\
         0 <= ref_cnt < 4294967296 /\
         0 <= ref_stride < 4294967296 /\
         0 <= start < 4294967296 /\
         0 <= count < 4294967296 /\
         0 <= key_off < 4294967296 /\
         0 <= str_count < 4294967296 /\
         Memory.scalar_valid Core.TInt (Core.VInt sec_flags) = true /\
         Memory.scalar_valid Core.TInt (Core.VInt ref_flags) = true /\
         Memory.scalar_valid Core.TInt (Core.VInt pos) = true)
    (fun args heap results heap' =>
       forall buf_val offsets_val data_val sec_off sec_stride ref_off
              start count key_off str_count ref_pres offsets16 pos,
         H.lookup "index.Buffer" args = Some buf_val ->
         H.lookup "index.StringOffsets" args = Some offsets_val ->
         H.lookup "index.StringData" args = Some data_val ->
         H.lookup "index.Section.Offset" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 sec_off)) ->
         H.lookup "index.Section.Stride" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 sec_stride)) ->
         H.lookup "index.RefVector.Offset" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 ref_off)) ->
         H.lookup "index.RefVector.Present" args =
           Some (Memory.Leaf (Core.VBool ref_pres)) ->
         H.lookup "index.Start" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 start)) ->
         H.lookup "index.Count" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 count)) ->
         H.lookup "index.KeyOffset" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 key_off)) ->
         H.lookup "index.StringCount" args =
           Some (Memory.WordValue (Words.Word Words.Uint32 str_count)) ->
         H.lookup "index.Offsets16" args =
           Some (Memory.Leaf (Core.VBool offsets16)) ->
         H.lookup "position" args = Some (Memory.Leaf (Core.VInt pos)) ->
         exists ret_val,
           results = [ret_val] /\
           owned_or_nil heap' ret_val /\
           SliceOps.len (SliceOps.hdr_raw ret_val) =
             SliceOps.cap (SliceOps.hdr_raw ret_val) /\
           SliceOps.elements heap' (SliceOps.hdr_raw ret_val) =
             string_key_at_model
               (SliceOps.elements heap (SliceOps.hdr_raw buf_val))
               (SliceOps.elements heap (SliceOps.hdr_raw offsets_val))
               (SliceOps.elements heap (SliceOps.hdr_raw data_val))
               sec_off sec_stride ref_off start count key_off str_count
               ref_pres offsets16 pos /\
           (forall block,
              SliceOps.contents heap' block = SliceOps.contents heap block) /\
           (forall index obj,
              nth_error heap index = Some obj ->
              nth_error heap' index = Some obj)).

(**
  [internal_compare_spec] is the shared internal callee specification for
  [CompareBytesString], bounding the comparison result in [[-1, 1]] and
  preserving heap contents and existing heap slots.
*)
Definition internal_compare_spec : GoEffects.spec :=
  GoEffects.HSpec
    (fun args heap =>
       exists left_val right_str,
         H.lookup "left" args = Some left_val /\
         H.lookup "right" args = Some (Memory.StringValue right_str) /\
         owned_or_nil heap left_val /\
         Memory.string_valid right_str = true)
    (fun args heap results heap' =>
       exists cmp_val,
         results = [Memory.Leaf (Core.VInt cmp_val)] /\
         -1 <= cmp_val <= 1 /\
         (forall block,
            SliceOps.contents heap' block = SliceOps.contents heap block) /\
         (forall index obj,
            nth_error heap index = Some obj ->
            nth_error heap' index = Some obj)).
