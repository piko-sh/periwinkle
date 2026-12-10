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
From RocqHopper.Spec Require Import RSE Tactics.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll EntryHeapStep.
Import ListNotations.
Open Scope Z_scope.

(**
  [wp_hcall_str3_single] steps a single [StringOps3] intrinsic call at level 3 or above.

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level (at least 3).
  Takes [loop_invs] which supplies loop invariants.
  Takes [dst] which lists the destination result registers.
  Takes [callee_id] which identifies the string intrinsic.
  Takes [args] which are the call argument expressions.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [op] which is the resolved [StringOps3] operation.
  Takes [vals] which are the evaluated argument values.
*)
Lemma wp_hcall_str3_single
  program specs panic_prop strict level loop_invs
  dst callee_id args normal_post return_post
  locals heap op vals :
  SliceOps.slice_call program callee_id = None ->
  StringOps3.string_call program callee_id = Some op ->
  Nat.leb 3 level = true ->
  E.eval_values program args locals = Some vals ->
  (match StringOps3.eval op vals with
   | StringOps3.Values rs =>
       match GoEffectsExt.w_results level dst rs locals with
       | Some next_locals => GoEffects.on_normal normal_post next_locals heap
       | None             => False
       end
   | StringOps3.Panic _ => panic_prop
   | StringOps3.Ill     => False
   end) ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    (E.HCall dst callee_id args) normal_post return_post locals heap.
Proof.
  intros Hslice Hstr3 Hlevel Hvals Hbody.
  cbn [GoEffectsExt.wp].
  rewrite Hslice, Hstr3, Hlevel, Hvals.
  unfold GoEffectsExt.swp3.
  destruct (StringOps3.eval op vals) as [rs | payload |];
    [| exact Hbody | contradiction].
  destruct (GoEffectsExt.w_results level dst rs locals);
    [exact Hbody | contradiction].
Qed.

(**
  [wp_hcall_user_single] steps a level-5 user-defined Go function call using its
  registered contract in [specs].

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [loop_invs] which supplies loop invariants.
  Takes [dst] which lists the destination result registers.
  Takes [callee_id] which identifies the called Go function.
  Takes [args] which are the call argument expressions.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [vals] which are the evaluated argument values.
  Takes [callee_fn] which is the resolved callee function definition.
  Takes [callee_locals] which is the initial callee local environment.
*)
Lemma wp_hcall_user_single
  program specs panic_prop loop_invs
  dst callee_id args normal_post return_post
  locals heap vals callee_fn callee_locals :
  SliceOps.slice_call program callee_id = None ->
  StringOps3.string_call program callee_id = None ->
  StringOps2.string_call program callee_id = None ->
  StringOps.string_call program callee_id = None ->
  E.eval_values program args locals = Some vals ->
  E.prepare_function program callee_id [] vals = inl (callee_fn, callee_locals) ->
  GoEffects.arity true dst (E.function_results callee_fn)
    (GoEffects.spec_pre (specs callee_id) callee_locals heap /\
     forall rets next_heap,
       GoEffects.spec_post (specs callee_id) callee_locals heap rets next_heap ->
       GoEffects.ret_hyp true (E.function_results callee_fn) rets
         match GoEffectsExt.w_results 5 dst rets locals with
         | Some next_locals => GoEffects.on_normal normal_post next_locals next_heap
         | None             => False
         end) ->
  GoEffectsExt.wp program specs panic_prop true 5 loop_invs
    (E.HCall dst callee_id args) normal_post return_post locals heap.
Proof.
  intros Hslice Hstr3 Hstr2 Hstr1 Hvals Hprepared Hbody.
  cbn [GoEffectsExt.wp].
  rewrite Hslice, Hstr3, Hstr2, Hstr1, Hvals, Hprepared.
  exact Hbody.
Qed.

(**
  [assign_results_two] lifts two sequential local assignments into
  [StringOps4.assign_results] for a 2-element result list.

  Takes [name1] and [name2] which are the destination register names.
  Takes [val1] and [val2] which are the assigned result values.
  Takes [locals], [mid_locals], and [next_locals] which are the chained environments.
*)
Lemma assign_results_two name1 name2 val1 val2 locals mid_locals next_locals :
  StringOps4.assign_local name1 val1 locals = Some mid_locals ->
  StringOps4.assign_local name2 val2 mid_locals = Some next_locals ->
  StringOps4.assign_results [name1; name2] [val1; val2] locals = Some next_locals.
Proof.
  intros Hassign1 Hassign2.
  cbn [StringOps4.assign_results].
  rewrite Hassign1, Hassign2.
  reflexivity.
Qed.

(**
  [and8_bounds] proves that [StringOps3.and8] always returns a byte value in [0 .. 255].

  Takes [a] and [b] ([Z]) which are the integer operands.
*)
Lemma and8_bounds a b : 0 <= StringOps3.and8 a b < 256.
Proof.
  unfold StringOps3.and8, StringOps2.wrap8.
  destruct ((0 <=? Z.land a b) && (Z.land a b <? 256)) eqn:Hrange.
  - rh_bool_to_prop.
    lia.
  - apply Z.mod_pos_bound.
    lia.
Qed.

(**
  [vslice_reg_inv] inverts a [GoSlices.vslice_reg] predicate into either a valid slice
  header with capacity bounds or a nil interface value.

  Takes [heap] which is the current heap.
  Takes [args] which is the argument environment.
  Takes [name] which is the slice register name.
  Takes [value] which is the register value looked up in [args].
*)
Lemma vslice_reg_inv heap args name value :
  H.lookup name args = Some value ->
  GoSlices.vslice_reg heap args name ->
  (exists block offset len cap,
    SliceOps.hdr_opt value = Some (block, offset, len, cap) /\
    (offset + cap <= List.length (SliceOps.vcontents heap (Some block)))%nat /\
    (len <= cap)%nat /\
    (Z.of_nat cap < Core.int64_half)) \/
  (SliceOps.hdr_opt value = None /\ value = Memory.InterfaceValue None).
Proof.
  intros Hlookup Hreg.
  unfold GoSlices.vslice_reg in Hreg.
  rewrite Hlookup in Hreg.
  unfold SliceOps.vok in Hreg.
  destruct (SliceOps.hdr_opt value) as [[[[block offset] len] cap] |] eqn:Hheader.
  - left.
    destruct (SliceOps.hdr_opt_view value block offset len cap Hheader)
      as (_ & _ & Hlen_le_cap & Hcap_bound).
    exists block, offset, len, cap.
    repeat split; assumption.
  - right.
    split; [reflexivity | exact Hreg].
Qed.

(**
  [vseq_length_hdr] computes the logical [RSE.length] of a value slice directly from its
  header length [len].

  Takes [value] which is the slice interface value.
  Takes [block], [offset], [len], and [cap] which are the unpacked header components.
*)
Lemma vseq_length_hdr value block offset len cap :
  SliceOps.hdr_opt value = Some (block, offset, len, cap) ->
  RSE.length (GoSlices.vseq_of (Some value)) = Z.of_nat len.
Proof.
  intros Hheader.
  unfold GoSlices.vseq_of, RSE.length.
  cbn [RSE.elems].
  rewrite repeat_length.
  unfold SliceOps.vlen.
  rewrite Hheader.
  reflexivity.
Qed.

(**
  [vfield_index_hdr] simplifies indexing a projected field sequence [GoSlices.vfield_of]
  into a direct backing-array lookup at [offset + Z.to_nat index].

  Takes [heap] which is the current heap.
  Takes [value] which is the slice interface value.
  Takes [block], [offset], [len], and [cap] which are the unpacked header components.
  Takes [field_name] which is the projected struct field name.
  Takes [zero_val] which is the field's typed zero value.
  Takes [index] ([Z]) which is the in-bounds element index.
*)
Lemma vfield_index_hdr heap value block offset len cap field_name zero_val index :
  SliceOps.hdr_opt value = Some (block, offset, len, cap) ->
  0 <= index < Z.of_nat len ->
  RSE.index (GoSlices.vfield_of heap (Some value) field_name zero_val) index =
  SliceOps.num_of (SliceOps.conform zero_val
    (SliceOps.field_or zero_val field_name
      (nth (offset + Z.to_nat index)
        (SliceOps.vcontents heap (Some block))
        (Memory.RecordValue [])))).
Proof.
  intros Hheader Hindex.
  unfold GoSlices.vfield_of, RSE.index, RSE.length.
  cbn [RSE.elems].
  rewrite SliceOps.length_vfield_elems.
  assert (Hvlen : SliceOps.vlen value = len)
    by (unfold SliceOps.vlen; rewrite Hheader; reflexivity).
  rewrite Hvlen.
  destruct (Z.leb_spec 0 index); [| lia].
  destruct (Z.ltb_spec index (Z.of_nat len)); [| lia].
  cbn [andb].
  rewrite SliceOps.nth_vfield_elems by (rewrite Hvlen; lia).
  rewrite (SliceOps.nth_velems_hdr heap value block offset len cap
    (Z.to_nat index) Hheader) by lia.
  reflexivity.
Qed.

(**
  [cword_u32_bounds] proves that conforming any word value to [Words.Uint32] produces a
  valid unsigned 32-bit word in [0 .. 2^32 - 1].

  Takes [word] which is the input word value.
*)
Lemma cword_u32_bounds word :
  let conformed := SliceOps.cword (Words.Word Words.Uint32 0) word in
  Words.value_kind conformed = Words.Uint32 /\
  Words.value_validb conformed = true /\
  0 <= Words.value_integer conformed < 4294967296.
Proof.
  cbn.
  assert (Hkind :
    Words.value_kind (SliceOps.cword (Words.Word Words.Uint32 0) word) = Words.Uint32)
    by (exact (SliceOps.cword_kind (Words.Word Words.Uint32 0) word)).
  assert (Hvalid :
    Words.value_validb (SliceOps.cword (Words.Word Words.Uint32 0) word) = true)
    by (apply SliceOps.cword_valid; reflexivity).
  repeat split; [exact Hkind | exact Hvalid | |];
    pose proof (proj1 (Words.value_validb_true_iff _) Hvalid) as Hrange;
    unfold Words.in_range, Words.lower_bound, Words.upper_bound in Hrange;
    rewrite Hkind in Hrange;
    cbn in Hrange;
    unfold Words.uint32_modulus in Hrange;
    lia.
Qed.

(**
  [lex_compare_first_lt] evaluates [SliceOps.lex_compare] to [-1] when the leading
  element of the left list is strictly smaller.

  Takes [x] and [y] ([Z]) which are the leading elements.
  Takes [xs] and [ys] ([list Z]) which are the remaining tails.
*)
Lemma lex_compare_first_lt x y xs ys :
  x < y -> SliceOps.lex_compare (x :: xs) (y :: ys) = -1.
Proof.
  intros Hless.
  unfold SliceOps.lex_compare.
  rewrite (proj2 (Z.ltb_lt x y) Hless).
  reflexivity.
Qed.

(**
  [lex_compare_first_gt] evaluates [SliceOps.lex_compare] to [1] when the leading
  element of the left list is strictly greater.

  Takes [x] and [y] ([Z]) which are the leading elements.
  Takes [xs] and [ys] ([list Z]) which are the remaining tails.
*)
Lemma lex_compare_first_gt x y xs ys :
  y < x -> SliceOps.lex_compare (x :: xs) (y :: ys) = 1.
Proof.
  intros Hgreater.
  unfold SliceOps.lex_compare.
  destruct (Z.ltb_spec x y); [lia |].
  rewrite (proj2 (Z.ltb_lt y x) Hgreater).
  reflexivity.
Qed.

(**
  [lex_compare_bounds] proves that [SliceOps.lex_compare] always returns a three-way
  result in [-1 .. 1].

  Takes [xs] and [ys] ([list Z]) which are the two byte lists compared.
*)
Lemma lex_compare_bounds xs ys :
  -1 <= SliceOps.lex_compare xs ys <= 1.
Proof.
  revert ys.
  induction xs as [| x xs IH]; intros [| y ys];
    unfold SliceOps.lex_compare; fold SliceOps.lex_compare; try lia.
  destruct (x <? y); [lia |].
  destruct (y <? x); [lia |].
  apply IH.
Qed.

(**
  [segment_cons_hd] splits a non-empty in-bounds [SliceOps.segment] into its head
  element [nth offset elems 0] and its tail.

  Takes [offset] ([nat]) which is the starting index.
  Takes [count] ([nat]) which is the positive segment length.
  Takes [elems] ([list Z]) which is the backing list.
*)
Lemma segment_cons_hd offset count (elems : list Z) :
  (1 <= count)%nat ->
  (offset + count <= List.length elems)%nat ->
  exists tail, SliceOps.segment offset count elems = nth offset elems 0 :: tail.
Proof.
  intros Hpositive Hbounds.
  unfold SliceOps.segment.
  destruct count as [| count_pred]; [lia |].
  destruct (skipn offset elems) as [| head tail] eqn:Hskip.
  - pose proof (length_skipn offset elems) as Hskip_length.
    rewrite Hskip in Hskip_length.
    cbn in Hskip_length.
    lia.
  - exists (firstn count_pred tail).
    cbn [firstn].
    f_equal.
    replace offset with (offset + 0)%nat by lia.
    rewrite <- nth_skipn, Hskip.
    reflexivity.
Qed.

(**
  [rh_split_vslice_reg] splits every [GoSlices.vslice_reg] hypothesis into either a
  backing block header with capacity bounds or a nil slice.
*)
Ltac rh_split_vslice_reg :=
  repeat match goal with
  | Hlu : H.lookup ?name ?a = Some ?v, Hreg : GoSlices.vslice_reg ?h ?a ?name |- _ =>
      let Hinv := fresh "Hvsr" in
      pose proof (vslice_reg_inv h a name v Hlu Hreg) as Hinv;
      clear Hreg;
      let b := fresh "b" in
      let o := fresh "o" in
      let l := fresh "l" in
      let c := fresh "c" in
      let Hhdr := fresh "Hhdr" in
      let Hcap := fresh "Hcap" in
      let Hle := fresh "Hle" in
      let Hlt := fresh "Hlt" in
      destruct Hinv as [(b & o & l & c & Hhdr & Hcap & Hle & Hlt) | [Hhdr ->]]
  end;
  rh_entry_slice;
  rh_slice_bounds.

(**
  [rh_step_str3] symbolically executes one [StringOps3] intrinsic call goal and poses
  byte-range bounds for any resulting [StringOps3.and8] expression.
*)
Ltac rh_step_str3 :=
  eapply wp_hcall_str3_single;
  [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
  | cbn [StringOps3.string_call StringOps3.intrinsic String.eqb Ascii.eqb Bool.eqb];
    reflexivity
  | reflexivity
  | cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb]; reflexivity
  | cbn [StringOps3.eval StringOps3.byte_binary StringOps3.vint
         GoEffectsExt.w_results Nat.leb];
    try match goal with
    | |- context [StringOps3.and8 ?x ?y] => pose proof (and8_bounds x y)
    end;
    try (erewrite assign_results_one by rh_step_assign_local);
    cbn [GoEffects.on_normal] ].
