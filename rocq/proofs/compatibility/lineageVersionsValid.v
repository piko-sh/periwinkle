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
From RH.Subjects.proofs.compatibility.lineageVersionsValid Require Import
  lineageVersionsValid_contract_subject.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [lvv_pre] states the entry precondition for [lineageVersionsValid], requiring a valid
  registered [versions] slice whose elements lie in the [uint32] range.

  Takes [args] ([Sem.args]) which are the entry argument bindings.
  Takes [heap] ([Memory.heap]) which is the entry heap state.
*)
Local Definition lvv_pre (args : Sem.args) (heap : Memory.heap) : Prop :=
  True /\
  Sem.slice_reg heap args "versions" /\
  RecordValues.slice_register heap args "versions" /\
  Sem.slice_in heap args "versions" 0 4294967296.

(**
  [lvv_post] states the postcondition of [lineageVersionsValid]: empty slices return
  [false], and returning [true] implies a positive first version followed by strictly
  consecutive increments of 1.

  Takes [args] ([Sem.args]) which are the entry argument bindings.
  Takes [heap] ([Memory.heap]) which is the entry heap state.
  Takes [result] ([Sem.result]) which is the returned boolean value list.
  Takes [post_heap] ([Memory.heap]) which is the exit heap state.
*)
Local Definition lvv_post
    (args : Sem.args)
    (heap : Memory.heap)
    (result : Sem.result)
    (post_heap : Memory.heap) : Prop :=
  (RSE.length (Sem.hseq heap args "versions") = 0 -> ~ Sem.result_bool result = true) /\
  (Sem.result_bool result = true ->
    RSE.length (Sem.hseq heap args "versions") > 0 /\
    RSE.index (Sem.hseq heap args "versions") 0 > 0) /\
  (Sem.result_bool result = true ->
    forall idx,
      1 <= idx < RSE.length (Sem.hseq heap args "versions") ->
      RSE.index (Sem.hseq heap args "versions") idx >
        RSE.index (Sem.hseq heap args "versions") (idx - 1) /\
      RSE.index (Sem.hseq heap args "versions") idx -
        RSE.index (Sem.hseq heap args "versions") (idx - 1) = 1).

(**
  [lvv_temps] captures the shape and validity invariants of all temporary and local
  registers written inside the main loop of [lineageVersionsValid].

  Takes [env] ([E.env]) which is the current local environment.
*)
Local Definition lvv_temps (env : E.env) : Prop :=
  (exists val, H.lookup "#t5" env = Some (Memory.Leaf (Core.VInt val))) /\
  (exists val, H.lookup "#t6" env = Some (Memory.Leaf (Core.VInt val))) /\
  (exists val,
    H.lookup "#t7" env = Some (Memory.WordValue (Words.Word Words.Uint32 val)) /\
    Words.validb Words.Uint32 val = true) /\
  (exists val,
    H.lookup "previous" env = Some (Memory.WordValue (Words.Word Words.Uint32 val)) /\
    Words.validb Words.Uint32 val = true) /\
  (exists val, H.lookup "#t8" env = Some (Memory.Leaf (Core.VInt val))) /\
  (exists val,
    H.lookup "#t9" env = Some (Memory.WordValue (Words.Word Words.Uint32 val)) /\
    Words.validb Words.Uint32 val = true) /\
  (exists val,
    H.lookup "current" env = Some (Memory.WordValue (Words.Word Words.Uint32 val)) /\
    Words.validb Words.Uint32 val = true) /\
  (exists flag, H.lookup "#t10" env = Some (Memory.Leaf (Core.VBool flag))) /\
  (exists flag, H.lookup "#t13" env = Some (Memory.Leaf (Core.VBool flag))) /\
  (exists val,
    H.lookup "#t11" env = Some (Memory.WordValue (Words.Word Words.Uint32 val)) /\
    Words.validb Words.Uint32 val = true) /\
  (exists flag, H.lookup "#t12" env = Some (Memory.Leaf (Core.VBool flag))).

(**
  [lvv_inv] is the loop invariant for [lineageVersionsValid], linking the owned
  [versions] slice header, loop counter [index], verified prefix of consecutive
  versions, and register shapes.

  Takes [init_env] ([E.env]) which is the entry environment.
  Takes [init_heap] ([Memory.heap]) which is the entry heap.
  Takes [env] ([E.env]) which is the loop environment.
  Takes [heap] ([Memory.heap]) which is the loop heap.
*)
Local Definition lvv_inv
    (init_env : E.env)
    (init_heap : Memory.heap)
    (env : E.env)
    (heap : Memory.heap) : Prop :=
  exists blk off len cap idx,
    H.lookup "versions" env = Some (SliceOps.value_of (SliceOps.Hdr (Some blk) off len cap)) /\
    H.lookup "index" env = Some (Memory.Leaf (Core.VInt idx)) /\
    Z.of_nat len = RSE.length (Sem.local_hseq init_heap init_env "versions") /\
    (len <= cap)%nat /\
    Z.of_nat cap < Core.int64_half /\
    1 <= idx <= Z.of_nat len /\
    SliceOps.elems_in 0 4294967296 (SliceOps.contents heap (Some blk)) /\
    (forall elem_idx,
      0 <= elem_idx < Z.of_nat len ->
      nth (off + Z.to_nat elem_idx) (SliceOps.contents heap (Some blk)) 0 =
        RSE.index (Sem.local_hseq init_heap init_env "versions") elem_idx) /\
    RSE.index (Sem.local_hseq init_heap init_env "versions") 0 > 0 /\
    (forall elem_idx,
      1 <= elem_idx < idx ->
      RSE.index (Sem.local_hseq init_heap init_env "versions") elem_idx >
        RSE.index (Sem.local_hseq init_heap init_env "versions") (elem_idx - 1) /\
      RSE.index (Sem.local_hseq init_heap init_env "versions") elem_idx -
        RSE.index (Sem.local_hseq init_heap init_env "versions") (elem_idx - 1) = 1) /\
    lvv_temps env.

(**
  [lvv_invs] attaches [lvv_inv] to loop 0 of [lineageVersionsValid] for partial
  correctness verification.

  Takes [fn_name] ([string]) which is the function name queried.
  Takes [init_env] ([E.env]) which is the entry environment.
  Takes [init_heap] ([Memory.heap]) which is the entry heap.
*)
Local Definition lvv_invs
    (fn_name : string)
    (init_env : E.env)
    (init_heap : Memory.heap) : Sem.invariants :=
  if String.eqb fn_name "lineageVersionsValid" then
    [(Sem.loop_of body "lineageVersionsValid" 0, lvv_inv init_env init_heap)]
  else
    [].

(**
  [lvv_tinvs] existentially abstracts the entry heap in [lvv_inv] for total correctness
  verification.

  Takes [fn_name] ([string]) which is the function name queried.
  Takes [init_env] ([E.env]) which is the entry environment.
*)
Local Definition lvv_tinvs (fn_name : string) (init_env : E.env) : GoEffects.invariants :=
  if String.eqb fn_name "lineageVersionsValid" then
    [(Sem.loop_of body "lineageVersionsValid" 0,
      fun env heap => exists init_heap, lvv_inv init_env init_heap env heap)]
  else
    [].

(**
  [lvv_ranks] assigns a constant call-graph rank to [lineageVersionsValid].

  Takes [fn_id] ([string]) which is the function identifier queried.
*)
Local Definition lvv_ranks (fn_id : string) : GoEffectsTotal.rank :=
  if String.eqb fn_id "lineageVersionsValid" then
    GoEffectsTotal.Rank 1 (fun _ _ => 0)
  else
    GoEffectsTotal.no_rank.

(**
  [lvv_meas] supplies the loop termination measure [len(versions) - index] for loop 0 of
  [lineageVersionsValid].

  Takes [fn_name] ([string]) which is the function name queried.
  Takes [init_env] ([E.env]) which is the entry environment.
*)
Local Definition lvv_meas (fn_name : string) (init_env : E.env) : GoEffectsTotal.measures :=
  if String.eqb fn_name "lineageVersionsValid" then
    [(Sem.loop_of body "lineageVersionsValid" 0,
      fun env heap =>
        RSE.length (Sem.local_hseq heap env "versions") - Sem.local_int env "index")]
  else
    [].

(**
  [res_bool] simplifies [Sem.result_bool] on a singleton boolean return value.

  Takes [flag] ([bool]) which is the returned boolean.
*)
Local Lemma res_bool flag : Sem.result_bool [Memory.Leaf (Core.VBool flag)] = flag.
Proof.
  reflexivity.
Qed.

(**
  [lint_v] evaluates [Sem.local_int] when a local register holds an integer leaf.

  Takes [env] ([E.env]) which is the local environment.
  Takes [slot_name] ([string]) which is the register name.
  Takes [val] ([Z]) which is the stored integer.
*)
Local Lemma lint_v env slot_name val :
  H.lookup slot_name env = Some (Memory.Leaf (Core.VInt val)) ->
  Sem.local_int env slot_name = val.
Proof.
  intros Hlookup.
  unfold Sem.local_int, GoEffects.local_int, GoEffects.int.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [hdr_raw_of] recovers the raw slice header from a constructed slice value.

  Takes [blk] ([nat]) which is the backing block identifier.
  Takes [off] ([nat]) which is the starting offset.
  Takes [len] ([nat]) which is the slice length.
  Takes [cap] ([nat]) which is the slice capacity.
*)
Local Lemma hdr_raw_of blk off len cap :
  SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some blk) off len cap)) =
    SliceOps.Hdr (Some blk) off len cap.
Proof.
  unfold SliceOps.hdr_raw, SliceOps.value_of.
  cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
  rewrite String.eqb_refl.
  reflexivity.
Qed.

(**
  [hdr_opt_of] extracts the optional header tuple from a well-bounded slice value.

  Takes [blk] ([nat]) which is the backing block identifier.
  Takes [off] ([nat]) which is the starting offset.
  Takes [len] ([nat]) which is the slice length.
  Takes [cap] ([nat]) which is the slice capacity.
*)
Local Lemma hdr_opt_of blk off len cap :
  (len <= cap)%nat ->
  Z.of_nat cap < Core.int64_half ->
  SliceOps.hdr_opt (SliceOps.value_of (SliceOps.Hdr (Some blk) off len cap)) =
    Some (blk, off, len, cap).
Proof.
  intros Hle Hlt.
  unfold SliceOps.hdr_opt, SliceOps.value_of.
  cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
  rewrite String.eqb_refl.
  rewrite (proj2 (Z.leb_le (Z.of_nat len) (Z.of_nat cap)) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt (Z.of_nat cap) Core.int64_half) Hlt).
  reflexivity.
Qed.

(**
  [sv64] checks scalar validity for a signed 64-bit integer within bounds.

  Takes [val] ([Z]) which is the signed integer value.
*)
Local Lemma sv64 val :
  - Core.int64_half <= val < Core.int64_half ->
  Memory.scalar_valid Core.TInt (Core.VInt val) = true.
Proof.
  unfold Core.int64_half.
  intros [Hlow Hhigh].
  exact (GoEffectsExt.scalar_valid_int64_ext val Hlow Hhigh).
Qed.

(**
  [u32_valid] proves [Words.validb Words.Uint32] for any integer in [[0, 2^32)].

  Takes [val] ([Z]) which is the unsigned 32-bit integer.
*)
Local Lemma u32_valid val :
  0 <= val < 4294967296 ->
  Words.validb Words.Uint32 val = true.
Proof.
  intros Hval.
  unfold Words.validb, Words.lower_bound, Words.upper_bound, Words.uint32_modulus.
  apply andb_true_iff.
  split.
  - apply Z.leb_le.
    lia.
  - apply Z.ltb_lt.
    lia.
Qed.

(**
  [cmp_u32] evaluates [Operations.compare] on two valid [uint32] words.

  Takes [op] ([Operations.comparison]) which is the comparison operator.
  Takes [lhs] and [rhs] ([Z]) which are the unsigned 32-bit operands.
*)
Local Lemma cmp_u32 op lhs rhs :
  0 <= lhs < 4294967296 ->
  0 <= rhs < 4294967296 ->
  Operations.compare op (Words.Word Words.Uint32 lhs) (Words.Word Words.Uint32 rhs) =
    Some
      (match op with
       | Operations.Eq => lhs =? rhs
       | Operations.Lt => lhs <? rhs
       | Operations.Le => lhs <=? rhs
       end).
Proof.
  intros Hlhs Hrhs.
  unfold Operations.compare, Operations.compatible, Words.value_validb.
  cbn.
  rewrite (u32_valid _ Hlhs), (u32_valid _ Hrhs).
  reflexivity.
Qed.

(**
  [sub_u32] evaluates non-underflowing [uint32] subtraction without wraparound.

  Takes [lhs] and [rhs] ([Z]) which are the minuend and subtrahend.
*)
Local Lemma sub_u32 lhs rhs :
  0 <= lhs < 4294967296 ->
  0 <= rhs < 4294967296 ->
  rhs < lhs ->
  Operations.eval_binary Operations.Sub
    (Words.Word Words.Uint32 lhs)
    (Words.Word Words.Uint32 rhs) =
    Some (Words.Word Words.Uint32 (lhs - rhs)).
Proof.
  intros Hlhs Hrhs Hlt.
  unfold Operations.eval_binary, Operations.compatible, Words.value_validb, Words.of_Z.
  cbn.
  rewrite (u32_valid _ Hlhs), (u32_valid _ Hrhs).
  rewrite (rh_normalize_uint32_id (lhs - rhs) ltac:(lia)).
  reflexivity.
Qed.

(**
  [prim4_asgn] discharges a level-4 primitive assignment step once the right-hand side
  evaluates and [StringOps4.assign_local] succeeds.

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [panic_ok] ([Prop]) which is the panic obligation.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [level] ([nat]) which is the semantics level (at least 4).
  Takes [slot_name] ([string]) which is the assigned register.
  Takes [rhs] ([E.expr]) which is the assigned expression.
  Takes [val] ([Memory.mem_value]) which is the evaluated value.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [env] and [next_env] ([E.env]) which are the before and after environments.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Lemma prim4_asgn prog panic_ok strict level slot_name rhs val post env next_env heap :
  (4 <= level)%nat ->
  E.eval_expr prog rhs env = Some val ->
  StringOps4.assign_local slot_name val env = Some next_env ->
  GoEffects.on_normal post next_env heap ->
  GoEffectsExt.prim4 prog panic_ok strict level
    (H.HAssign slot_name (E.lower_expr prog env rhs)) post env heap.
Proof.
  intros Hlvl Heval Hasgn Hpost.
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, StringOps4.heap_execute,
    StringOps4.write_register, E.lower_expr.
  rewrite (proj2 (Nat.leb_le 4 level) Hlvl), Heval.
  cbn [H.eval_expr].
  rewrite Hasgn.
  exact Hpost.
Qed.

(**
  [sc_own] identifies the [#slice.own] intrinsic in [body].
*)
Local Lemma sc_own :
  SliceOps.slice_call (GoEffects.program body) "#slice.own" = Some SliceOps.Own.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_len] identifies the [#slice.len] intrinsic in [body].
*)
Local Lemma sc_len :
  SliceOps.slice_call (GoEffects.program body) "#slice.len" = Some SliceOps.Len.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_get] identifies the [#slice.get] intrinsic in [body].
*)
Local Lemma sc_get :
  SliceOps.slice_call (GoEffects.program body) "#slice.get" = Some SliceOps.Get.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [twp_assoc] right-associates sequential composition under total weakest preconditions.

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank measure bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [stmt1], [stmt2], and [stmt3] ([E.stmt]) which are the sequenced statements.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the heap state.
*)
Local Lemma twp_assoc prog specs ranks level bound invs meas stmt1 stmt2 stmt3
    post ret_post env heap :
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq stmt1 (E.HSeq stmt2 stmt3)) post ret_post env heap ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq (E.HSeq stmt1 stmt2) stmt3) post ret_post env heap.
Proof.
  exact (fun Htwp => Htwp).
Qed.

(**
  [asgn_i] simplifies [StringOps4.assign_local] when writing an integer to a slot
  already holding an integer.

  Takes [slot_name] ([string]) which is the target register.
  Takes [val] ([Z]) which is the integer value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_i slot_name val env :
  (exists prev_val, H.lookup slot_name env = Some (Memory.Leaf (Core.VInt prev_val))) ->
  StringOps4.assign_local slot_name (Memory.Leaf (Core.VInt val)) env =
    Some (H.update slot_name (Memory.Leaf (Core.VInt val)) env).
Proof.
  intros [prev_val Hlookup].
  unfold StringOps4.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [asgn_b1] simplifies [H.assign_local] when writing a boolean to a slot already holding
  a boolean.

  Takes [slot_name] ([string]) which is the target register.
  Takes [flag] ([bool]) which is the boolean value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_b1 slot_name flag env :
  (exists prev_flag, H.lookup slot_name env = Some (Memory.Leaf (Core.VBool prev_flag))) ->
  H.assign_local slot_name (Memory.Leaf (Core.VBool flag)) env =
    Some (H.update slot_name (Memory.Leaf (Core.VBool flag)) env).
Proof.
  intros [prev_flag Hlookup].
  unfold H.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [asgn_b2] lifts [asgn_b1] to [StringOps4.assign_local].

  Takes [slot_name] ([string]) which is the target register.
  Takes [flag] ([bool]) which is the boolean value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_b2 slot_name flag env :
  (exists prev_flag, H.lookup slot_name env = Some (Memory.Leaf (Core.VBool prev_flag))) ->
  StringOps4.assign_local slot_name (Memory.Leaf (Core.VBool flag)) env =
    Some (H.update slot_name (Memory.Leaf (Core.VBool flag)) env).
Proof.
  intros Hlookup.
  exact (StringOps4.assign_local_extends _ _ _ _ (asgn_b1 slot_name flag env Hlookup)).
Qed.

(**
  [asgn_u32_1] simplifies [H.assign_local] when writing a valid [uint32] word to a slot
  already holding a valid [uint32] word.

  Takes [slot_name] ([string]) which is the target register.
  Takes [val] ([Z]) which is the unsigned 32-bit value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_u32_1 slot_name val env :
  (exists prev_val,
    H.lookup slot_name env = Some (Memory.WordValue (Words.Word Words.Uint32 prev_val)) /\
    Words.validb Words.Uint32 prev_val = true) ->
  Words.validb Words.Uint32 val = true ->
  H.assign_local slot_name (Memory.WordValue (Words.Word Words.Uint32 val)) env =
    Some (H.update slot_name (Memory.WordValue (Words.Word Words.Uint32 val)) env).
Proof.
  intros [prev_val [Hlookup Hprev]] Hval.
  unfold H.assign_local.
  rewrite Hlookup.
  unfold StringOps4.H.same_shape, Words.value_validb.
  cbn.
  rewrite Hprev, Hval.
  reflexivity.
Qed.

(**
  [asgn_u32_2] lifts [asgn_u32_1] to [StringOps4.assign_local].

  Takes [slot_name] ([string]) which is the target register.
  Takes [val] ([Z]) which is the unsigned 32-bit value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_u32_2 slot_name val env :
  (exists prev_val,
    H.lookup slot_name env = Some (Memory.WordValue (Words.Word Words.Uint32 prev_val)) /\
    Words.validb Words.Uint32 prev_val = true) ->
  Words.validb Words.Uint32 val = true ->
  StringOps4.assign_local slot_name (Memory.WordValue (Words.Word Words.Uint32 val)) env =
    Some (H.update slot_name (Memory.WordValue (Words.Word Words.Uint32 val)) env).
Proof.
  intros Hlookup Hval.
  exact (StringOps4.assign_local_extends _ _ _ _
    (asgn_u32_1 slot_name val env Hlookup Hval)).
Qed.

(**
  [own_ver] characterises the [#slice.own] result on the entry [versions] slice,
  yielding an explicit owned header and backing block in both non-nil and nil cases.

  Takes [gen] ([SliceOps.gen]) which is the fresh-block generator token.
  Takes [slice_val] ([Memory.mem_value]) which is the entry slice value.
  Takes [heap] ([Memory.heap]) which is the entry heap.
*)
Local Lemma own_ver gen slice_val heap :
  SliceOps.hin heap slice_val 0 4294967296 ->
  (exists blk off len cap,
    SliceOps.hdr_opt slice_val = Some (blk, off, len, cap) /\
    (len <= cap)%nat /\
    Z.of_nat cap < Core.int64_half) \/
  (SliceOps.hdr_opt slice_val = None /\ slice_val = Memory.InterfaceValue None) ->
  exists blk off len cap next_heap,
    SliceOps.eval gen SliceOps.Own [slice_val] heap =
      SliceOps.Values [SliceOps.value_of (SliceOps.Hdr (Some blk) off len cap)] next_heap /\
    Z.of_nat len = RSE.length (GoSlices.hseq_of heap (Some slice_val)) /\
    (len <= cap)%nat /\
    Z.of_nat cap < Core.int64_half /\
    SliceOps.elems_in 0 4294967296 (SliceOps.contents next_heap (Some blk)) /\
    (forall elem_idx,
      0 <= elem_idx < Z.of_nat len ->
      nth (off + Z.to_nat elem_idx) (SliceOps.contents next_heap (Some blk)) 0 =
        RSE.index (GoSlices.hseq_of heap (Some slice_val)) elem_idx).
Proof.
  intros Hhin [(blk & off & len & cap & Hhdr & Hle & Hlt) | [Hhdr Hnil]].
  - exists blk, off, len, cap, heap.
    rewrite (rh_slice_own_hdr gen slice_val heap blk off len cap Hhdr).
    rewrite (rh_hseq_length_hdr heap slice_val blk off len cap Hhdr).
    unfold SliceOps.hin in Hhin.
    rewrite Hhdr in Hhin.
    repeat split; try assumption; try reflexivity.
    intros elem_idx Hidx.
    rewrite (rh_hseq_index_hdr heap slice_val blk off len cap elem_idx Hhdr Hidx).
    reflexivity.
  - subst slice_val.
    exists (List.length heap), 0%nat, 0%nat, 0%nat, (heap ++ [SliceOps.block []])%list.
    rewrite rh_slice_own_nil, rh_hseq_length_nil.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [lia |].
    split; [unfold Core.int64_half; lia |].
    split.
    + rewrite SliceOps.contents_block_at.
      reflexivity.
    + intros elem_idx Hidx.
      lia.
Qed.

(**
  [scbn] simplifies expression evaluation and assignment primitives without expanding
  environment lookups.
*)
Local Ltac scbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results StringOps4.heap_execute
       StringOps4.write_register StringOps4.assign_results StringOps4.assign_local
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr Core.eval_bin
       option_map Nat.leb Nat.eqb Memory.value_valid Words.value_validb Words.of_Z
       SliceOps.vint H.assign_local Numeric.eval Numeric.integer Numeric.converted
       Numeric.lift_word Operations.compare Operations.eval_binary
       Operations.compatible Words.value_kind Words.value_integer Words.kind_eqb
       andb orb].

(**
  [lcbn] extends [scbn] to also reduce concrete environment lookups and updates.
*)
Local Ltac lcbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results StringOps4.heap_execute
       StringOps4.write_register StringOps4.assign_results StringOps4.assign_local
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr Core.eval_bin
       option_map Nat.leb Nat.eqb Memory.value_valid Words.value_validb Words.of_Z
       SliceOps.vint H.assign_local Numeric.eval Numeric.integer Numeric.converted
       Numeric.lift_word Operations.compare Operations.eval_binary
       Operations.compatible Words.value_kind Words.value_integer Words.kind_eqb
       andb orb H.lookup H.update String.eqb Ascii.eqb Bool.eqb].

(**
  [hcbn] extends [lcbn] to also reduce shape-equality predicates.
*)
Local Ltac hcbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results StringOps4.heap_execute
       StringOps4.write_register StringOps4.assign_results StringOps4.assign_local
       StringOps4.H.same_shape Control.same_shape E.lower_expr E.eval_expr
       E.eval_values StringOps4.H.eval_expr Core.eval_bin option_map Nat.leb
       Nat.eqb Memory.value_valid Words.value_validb Words.of_Z SliceOps.vint
       H.assign_local Numeric.eval Numeric.integer Numeric.converted
       Numeric.lift_word Operations.compare Operations.eval_binary
       Operations.compatible Words.value_kind Words.value_integer Words.kind_eqb
       andb orb H.lookup H.update String.eqb Ascii.eqb Bool.eqb].

(**
  [lup_eq] resolves a lookup on the key most recently written by [H.update].

  Takes [key] ([string]) which is the looked-up register name.
  Takes [val] ([Memory.mem_value]) which is the stored value.
  Takes [env] ([E.env]) which is the underlying environment.
*)
Local Lemma lup_eq key val env : H.lookup key (H.update key val env) = Some val.
Proof.
  rewrite GoEffects.lookup_update, String.eqb_refl.
  reflexivity.
Qed.

(**
  [lup_neq] skips an [H.update] on a distinct register key.

  Takes [key] ([string]) which is the looked-up register name.
  Takes [other_key] ([string]) which is the updated register name.
  Takes [val] ([Memory.mem_value]) which is the updated value.
  Takes [env] ([E.env]) which is the underlying environment.
*)
Local Lemma lup_neq key other_key val env :
  String.eqb key other_key = false ->
  H.lookup key (H.update other_key val env) = H.lookup key env.
Proof.
  intros Hneq.
  rewrite GoEffects.lookup_update, Hneq.
  reflexivity.
Qed.

(**
  [lup] repeatedly simplifies [H.lookup] over nested [H.update] layers.
*)
Local Ltac lup :=
  repeat match goal with
  | |- context [H.lookup ?key (H.update ?other_key ?val ?env)] =>
      first
        [ rewrite (lup_eq key val env)
        | rewrite (lup_neq key other_key val env) by (vm_compute; reflexivity) ]
  end.

(**
  [hide1] abstracts a subterm behind a fresh variable to prevent [cbn] from unfolding
  continuations during symbolic stepping.

  Takes [T] ([Type]) which is the type of the abstracted subterm.
  Takes [pred] ([T -> Prop]) which is the goal context.
  Takes [term] ([T]) which is the subterm to hide.
*)
Local Lemma hide1 {T : Type} (pred : T -> Prop) (term : T) :
  (forall hidden, hidden = term -> pred hidden) -> pred term.
Proof.
  intros Hpred.
  exact (Hpred term eq_refl).
Qed.

(**
  [reassoc] right-associates nested [E.HSeq] nodes in both [wp] and [twp] goals.
*)
Local Ltac reassoc :=
  repeat match goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply twp_assoc
  end.

(**
  [step_with] unfolds one statement under [wp] or [twp] while keeping continuations and
  branch bodies hidden, then runs [tac] on the active head step.

  Takes [tac] which is the simplification tactic applied after unfolding the head.
*)
Local Ltac step_with tac :=
  reassoc;
  lazymatch goal with
  | |- GoEffectsExt.wp ?prog ?specs ?panic_ok ?strict ?lvl ?invs
         ?stmt ?post ?ret_post ?env ?heap =>
      let q := fresh "q" in
      let Hq := fresh "Hq" in
      let rr := fresh "rr" in
      let Hrr := fresh "Hrr" in
      refine (hide1 (fun q =>
        GoEffectsExt.wp prog specs panic_ok strict lvl invs stmt q ret_post env heap) post _);
      intros q Hq;
      refine (hide1 (fun rr =>
        GoEffectsExt.wp prog specs panic_ok strict lvl invs stmt q rr env heap) ret_post _);
      intros rr Hrr;
      (lazymatch stmt with
       | E.HSeq (E.HIf ?cond ?then_br ?else_br) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1 (fun r =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HIf cond then_br else_br) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1 (fun bt =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HIf cond bt else_br) r) q rr env heap) then_br _);
           intros bt Ht;
           refine (hide1 (fun be =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HIf cond bt be) r) q rr env heap) else_br _);
           intros be He;
           cbn [GoEffectsExt.wp];
           tac;
           subst bt be r
       | E.HSeq (E.HFor ?cond ?loop_body ?post_stmt) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bb := fresh "bb" in
           let Hb := fresh "Hb" in
           let bp := fresh "bp" in
           let Hp := fresh "Hp" in
           refine (hide1 (fun r =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HFor cond loop_body post_stmt) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1 (fun bb =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HFor cond bb post_stmt) r) q rr env heap) loop_body _);
           intros bb Hb;
           refine (hide1 (fun bp =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HFor cond bb bp) r) q rr env heap) post_stmt _);
           intros bp Hp;
           cbn [GoEffectsExt.wp];
           subst bb bp r
       | E.HSeq ?head ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           refine (hide1 (fun r =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq head r) q rr env heap) rest _);
           intros r Hr;
           cbn [GoEffectsExt.wp];
           tac;
           subst r
       | E.HIf ?cond ?then_br ?else_br =>
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1 (fun bt =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HIf cond bt else_br) q rr env heap) then_br _);
           intros bt Ht;
           refine (hide1 (fun be =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HIf cond bt be) q rr env heap) else_br _);
           intros be He;
           cbn [GoEffectsExt.wp];
           tac;
           subst bt be
       | _ =>
           cbn [GoEffectsExt.wp];
           tac
       end);
      subst q rr;
      cbn [GoEffects.on_normal]
  | |- GoEffectsTotal.twp ?prog ?specs ?ranks ?lvl ?bound ?invs ?meas
         ?stmt ?post ?ret_post ?env ?heap =>
      let q := fresh "q" in
      let Hq := fresh "Hq" in
      let rr := fresh "rr" in
      let Hrr := fresh "Hrr" in
      refine (hide1 (fun q =>
        GoEffectsTotal.twp prog specs ranks lvl bound invs meas
          stmt q ret_post env heap) post _);
      intros q Hq;
      refine (hide1 (fun rr =>
        GoEffectsTotal.twp prog specs ranks lvl bound invs meas
          stmt q rr env heap) ret_post _);
      intros rr Hrr;
      (lazymatch stmt with
       | E.HSeq (E.HIf ?cond ?then_br ?else_br) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1 (fun r =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HIf cond then_br else_br) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1 (fun bt =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HIf cond bt else_br) r) q rr env heap) then_br _);
           intros bt Ht;
           refine (hide1 (fun be =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HIf cond bt be) r) q rr env heap) else_br _);
           intros be He;
           cbn [GoEffectsTotal.twp];
           tac;
           subst bt be r
       | E.HSeq (E.HFor ?cond ?loop_body ?post_stmt) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bb := fresh "bb" in
           let Hb := fresh "Hb" in
           let bp := fresh "bp" in
           let Hp := fresh "Hp" in
           refine (hide1 (fun r =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HFor cond loop_body post_stmt) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1 (fun bb =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HFor cond bb post_stmt) r) q rr env heap) loop_body _);
           intros bb Hb;
           refine (hide1 (fun bp =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HFor cond bb bp) r) q rr env heap) post_stmt _);
           intros bp Hp;
           cbn [GoEffectsTotal.twp];
           subst bb bp r
       | E.HSeq ?head ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           refine (hide1 (fun r =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq head r) q rr env heap) rest _);
           intros r Hr;
           cbn [GoEffectsTotal.twp];
           tac;
           subst r
       | E.HIf ?cond ?then_br ?else_br =>
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1 (fun bt =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HIf cond bt else_br) q rr env heap) then_br _);
           intros bt Ht;
           refine (hide1 (fun be =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HIf cond bt be) q rr env heap) else_br _);
           intros be He;
           cbn [GoEffectsTotal.twp];
           tac;
           subst bt be
       | _ =>
           cbn [GoEffectsTotal.twp];
           tac
       end);
      subst q rr;
      cbn [GoEffects.on_normal]
  | |- ?goal =>
      idtac "LVV_STEP_FAIL:" goal;
      fail 1
  end.

(**
  [step1] advances one statement using [scbn].
*)
Local Ltac step1 := step_with scbn.

(**
  [lstep1] advances one statement using [lcbn].
*)
Local Ltac lstep1 := step_with lcbn.

(**
  [hstep1] advances one statement using [hcbn].
*)
Local Ltac hstep1 := step_with hcbn.

(**
  [scall] rewrites a slice-intrinsic lookup lemma and steps using [scbn].

  Takes [lem] which is the intrinsic lookup lemma to rewrite.
*)
Local Ltac scall lem := step_with ltac:(rewrite lem; scbn).

(**
  [lcall] rewrites a slice-intrinsic lookup lemma and steps using [lcbn].

  Takes [lem] which is the intrinsic lookup lemma to rewrite.
*)
Local Ltac lcall lem := step_with ltac:(rewrite lem; lcbn).

(**
  [astep] steps a level-4 assignment using [prim4_asgn], discharging the right-hand side
  with [trhs] and the local assignment with [tlhs].

  Takes [trhs] which evaluates the right-hand side expression.
  Takes [tlhs] which discharges [StringOps4.assign_local].
*)
Local Ltac astep trhs tlhs :=
  step_with ltac:(idtac);
  eapply prim4_asgn;
  [ cbv [GoEffectsTotal.top_level]; lia
  | cbn [E.eval_expr Core.eval_bin option_map]; lup; trhs
  | tlhs
  | cbn [GoEffects.on_normal] ].

(**
  [step_lvv_prefix] steps from function entry through ownership acquisition, empty-slice
  check, first-element zero check, and loop-invariant initialisation.

  Takes [Hargs] which is the argument-extraction hypothesis.
  Takes [Hprep] which is the function-preparation hypothesis.
  Takes [Hpre] which is the entry precondition hypothesis.
  Takes [Hvs] which receives the lookup equation for ["versions"].
  Takes [Hret_false] which closes the early [return false] branches.
*)
Local Ltac step_lvv_prefix Hargs Hprep Hpre Hvs Hret_false :=
  let vs := fresh "vs" in
  let Hvm := fresh "Hvm" in
  let Hreg := fresh "Hreg" in
  let Hhin := fresh "Hhin" in
  let Hord := fresh "Hord" in
  let g1 := fresh "g1" in
  let blk := fresh "blk" in
  let off := fresh "off" in
  let len := fresh "len" in
  let cap := fresh "cap" in
  let h1 := fresh "h1" in
  let Hlen := fresh "Hlen" in
  let Hle := fresh "Hle" in
  let Hlt := fresh "Hlt" in
  let Hins := fresh "Hins" in
  let Hidx := fresh "Hidx" in
  let raw_val := fresh "raw_val" in
  let Hvsx := fresh "Hvsx" in
  let Hvx := fresh "Hvx" in
  let Hsh := fresh "Hsh" in
  let Hl0 := fresh "Hl0" in
  let Hlpos := fresh "Hlpos" in
  let Hv0 := fresh "Hv0" in
  let Hz0 := fresh "Hz0" in
  cbn [GoEffects.arg_values] in Hargs;
  destruct (H.lookup "versions" _) as [vs |] eqn:Hvs;
  cbn in Hargs;
  [| discriminate];
  injection Hargs as <-;
  unfold E.prepare_function in Hprep;
  cbn [body Sem.mk_func GoEffects.program exported_program E.functions H.lookup
       String.eqb Ascii.eqb Bool.eqb] in Hprep;
  match type of Hprep with
  | context [E.function_metadata_valid ?prog ?fn] =>
      replace (E.function_metadata_valid prog fn) with true in Hprep
        by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  replace (H.values_match [] []) with true in Hprep by reflexivity;
  destruct (H.values_match [vs] [Memory.Interface]) eqn:Hvm;
  [| discriminate];
  change ((Memory.typed Memory.Interface vs && true)%bool = true) in Hvm;
  rewrite andb_true_r in Hvm;
  inversion Hprep; subst; clear Hprep;
  destruct Hpre as [_ [Hreg [_ Hhin]]];
  rh_entry_slice;
  assert (Hord :
    (exists b o l c,
      SliceOps.hdr_opt vs = Some (b, o, l, c) /\
      (l <= c)%nat /\
      Z.of_nat c < Core.int64_half) \/
    (SliceOps.hdr_opt vs = None /\ vs = Memory.InterfaceValue None)) by
    (match goal with
     | Hs : _ \/ _ |- _ =>
         destruct Hs as [(b0 & o0 & l0 & c0 & Hhdr & _ & _ & Hle0 & Hlt0) | [Hhdr Hnil]];
         [left; exists b0, o0, l0, c0; auto | right; auto]
     end);
  lcall sc_own;
  unfold GoEffectsExt.swp5;
  intro g1;
  destruct (own_ver g1 vs _ Hhin Hord) as
    (blk & off & len & cap & h1 & -> & Hlen & Hle & Hlt & Hins & Hidx);
  lcbn;
  destruct (EntryHeap.typed_interface_inv vs Hvm) as [raw_val [Hvsx Hvx]];
  assert (Hsh :
    StringOps4.H.same_shape vs (SliceOps.value_of (SliceOps.Hdr (Some blk) off len cap)) =
      true) by
    (rewrite Hvsx; unfold StringOps4.H.same_shape; cbn in Hvx |- *;
     rewrite Hvx; reflexivity);
  rewrite Hsh;
  lcbn;
  lcall sc_len;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  cbn [SliceOps.len];
  lcbn;
  lstep1;
  lstep1;
  destruct (Z.of_nat len =? 0) eqn:Hl0;
  [ lstep1;
    lstep1;
    lstep1;
    Hret_false
  |];
  apply Z.eqb_neq in Hl0;
  assert (Hlpos : 0 < Z.of_nat len) by lia;
  lcall sc_get;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk Z.to_nat];
  rewrite (proj2 (Z.leb_le 0 0) ltac:(lia)), (proj2 (Z.ltb_lt 0 (Z.of_nat len)) Hlpos);
  pose proof (SliceOps.elems_in_nth 0 4294967296 _ (off + 0)%nat ltac:(lia) Hins) as Hv0;
  lcbn;
  lstep1;
  rewrite sv64 by (unfold Core.int64_half; lia);
  lcbn;
  unfold Words.of_Z;
  rewrite (rh_normalize_uint32_id _ Hv0);
  lcbn;
  lstep1;
  rewrite (cmp_u32 Operations.Eq _ 0 Hv0 ltac:(lia));
  lcbn;
  hstep1;
  lstep1;
  destruct (nth (off + 0)%nat (SliceOps.contents h1 (Some blk)) 0 =? 0) eqn:Hz0;
  [lstep1; Hret_false |];
  apply Z.eqb_neq in Hz0;
  lstep1;
  do 12 lstep1;
  step1;
  cbn [GoEffects.inv_lookup GoEffectsTotal.meas_lookup];
  repeat match goal with
  | |- context [if ?cond then _ else _] =>
      match cond with
      | true => fail 1
      | false => fail 1
      | _ => replace cond with true by (vm_compute; reflexivity); cbv iota
      end
  end;
  split;
  [ try match goal with
    | H : Z.of_nat _ = RSE.length (GoSlices.hseq_of ?hh _) |- exists (_ : Memory.heap), _ =>
        exists hh
    end;
    exists blk, off, len, cap, 1;
    unfold Sem.local_hseq, Sem.hseq;
    cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
    repeat match goal with |- _ /\ _ => split end;
    [ reflexivity
    | reflexivity
    | exact Hlen
    | exact Hle
    | exact Hlt
    | lia
    | lia
    | exact Hins
    | exact Hidx
    | rewrite <- (Hidx 0 ltac:(lia)); cbn [Z.to_nat] in *; lia
    | let kk := fresh "kk" in
      let Hkk := fresh "Hkk" in
      intros kk Hkk; lia
    | unfold lvv_temps;
      repeat match goal with |- _ /\ _ => split end;
      eexists;
      first [reflexivity | split; reflexivity] ]
  |].

(**
  [step_lvv_iter] symbolically executes one iteration of the main loop of
  [lineageVersionsValid], delegating early false returns to [Hret_false] and loop exit
  to [Hbreak].

  Takes [blk], [off], [len], [idx], and [heap] which describe the loop slice and index.
  Takes [Hver], [Hix], [Hins], and [Htmps] which are the corresponding invariant
  hypotheses.
  Takes [vp] and [vc] which name the previous and current version elements.
  Takes [Hret_false] which closes early [return false] branches.
  Takes [Hbreak] which closes the loop-exit break branch.
*)
Local Ltac step_lvv_iter blk off len idx heap Hver Hix Hins Htmps vp vc Hret_false Hbreak :=
  let Ht5 := fresh "Ht5" in
  let Ht6 := fresh "Ht6" in
  let Ht7 := fresh "Ht7" in
  let Hpr := fresh "Hpr" in
  let Ht8 := fresh "Ht8" in
  let Ht9 := fresh "Ht9" in
  let Hcu := fresh "Hcu" in
  let Ht10 := fresh "Ht10" in
  let Ht13 := fresh "Ht13" in
  let Ht11 := fresh "Ht11" in
  let Ht12 := fresh "Ht12" in
  let Hcmp := fresh "Hcmp" in
  let Hvp := fresh "Hvp" in
  let Hvc := fresh "Hvc" in
  let Hle := fresh "Hle" in
  let Hdiff := fresh "Hdiff" in
  cbn [E.eval_expr];
  scall sc_len;
  rewrite Hver;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  cbn [SliceOps.len];
  unfold SliceOps.vint;
  scbn;
  destruct Htmps as (Ht5 & Ht6 & Ht7 & Hpr & Ht8 & Ht9 & Hcu & Ht10 & Ht13 & Ht11 & Ht12);
  rewrite (asgn_i "#t5" (Z.of_nat len) _ Ht5);
  scbn;
  step1;
  lup;
  rewrite Hix;
  scbn;
  destruct (idx <? Z.of_nat len) eqn:Hcmp;
  [| apply Z.ltb_ge in Hcmp; step1; Hbreak];
  apply Z.ltb_lt in Hcmp;
  scall sc_get;
  lup;
  rewrite Hver, Hix;
  scbn;
  rewrite (Core.normalize64_identity (idx - 1)) by
    (unfold Core.signed64, Core.int64_half in *; lia);
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 (idx - 1)) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt (idx - 1) (Z.of_nat len)) ltac:(lia));
  unfold SliceOps.vint;
  scbn;
  set (vp := nth (off + Z.to_nat (idx - 1)) (SliceOps.contents heap (Some blk)) 0);
  assert (Hvp : 0 <= vp < 4294967296) by
    apply (SliceOps.elems_in_nth 0 4294967296 _ _ ltac:(lia) Hins);
  rewrite (asgn_i "#t6" vp) by (lup; exact Ht6);
  scbn;
  step1;
  lup;
  scbn;
  rewrite (sv64 vp (ltac:(unfold Core.int64_half; lia)));
  unfold Words.of_Z;
  rewrite (rh_normalize_uint32_id vp Hvp);
  rewrite (asgn_u32_1 "#t7" vp) by first [lup; exact Ht7 | apply u32_valid; exact Hvp];
  scbn;
  astep ltac:(reflexivity)
    ltac:(apply asgn_u32_2;
          [ lup; exact Hpr
          | apply u32_valid; exact Hvp ]);
  scall sc_get;
  lup;
  scbn;
  rewrite Hver, Hix;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 idx) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt idx (Z.of_nat len)) ltac:(lia));
  unfold SliceOps.vint;
  scbn;
  set (vc := nth (off + Z.to_nat idx) (SliceOps.contents heap (Some blk)) 0);
  assert (Hvc : 0 <= vc < 4294967296) by
    apply (SliceOps.elems_in_nth 0 4294967296 _ _ ltac:(lia) Hins);
  rewrite (asgn_i "#t8" vc) by (lup; exact Ht8);
  scbn;
  step1;
  lup;
  scbn;
  rewrite (sv64 vc (ltac:(unfold Core.int64_half; lia)));
  unfold Words.of_Z;
  rewrite (rh_normalize_uint32_id vc Hvc);
  rewrite (asgn_u32_1 "#t9" vc) by first [lup; exact Ht9 | apply u32_valid; exact Hvc];
  scbn;
  astep ltac:(reflexivity)
    ltac:(apply asgn_u32_2;
          [ lup; exact Hcu
          | apply u32_valid; exact Hvc ]);
  step1;
  lup;
  scbn;
  rewrite (cmp_u32 Operations.Le vc vp Hvc Hvp);
  scbn;
  rewrite (asgn_b1 "#t10" (vc <=? vp)) by (lup; exact Ht10);
  scbn;
  astep ltac:(reflexivity) ltac:(apply asgn_b2; lup; exact Ht13);
  step1;
  lup;
  scbn;
  destruct (vc <=? vp) eqn:Hle;
  [ step1;
    step1;
    lup;
    scbn;
    step1;
    Hret_false
  |];
  apply Z.leb_gt in Hle;
  step1;
  lup;
  scbn;
  rewrite (sub_u32 vc vp Hvc Hvp Hle);
  scbn;
  rewrite (asgn_u32_1 "#t11" (vc - vp)) by
    first [lup; exact Ht11 | apply u32_valid; lia];
  scbn;
  step1;
  lup;
  scbn;
  rewrite (cmp_u32 Operations.Eq (vc - vp) 1 ltac:(lia) ltac:(lia));
  scbn;
  rewrite (asgn_b1 "#t12" (vc - vp =? 1)) by (lup; exact Ht12);
  scbn;
  astep ltac:(reflexivity)
    ltac:(apply asgn_b2;
          lup;
          eexists;
          reflexivity);
  step1;
  lup;
  scbn;
  destruct (vc - vp =? 1) eqn:Hdiff;
  cbn [Bool.eqb];
  [| step1; Hret_false];
  apply Z.eqb_eq in Hdiff;
  step1;
  astep
    ltac:(rewrite Hix;
          cbn [Core.eval_bin option_map];
          rewrite (Core.normalize64_identity (idx + 1)) by
            (unfold Core.signed64, Core.int64_half in *; lia);
          reflexivity)
    ltac:(apply asgn_i; lup; exists idx; exact Hix).

(**
  [lvv_vc] establishes the parameterised program verification condition for
  [lineageVersionsValid], serving both functional correctness and panic freedom.

  Takes [panic_ok] ([Prop]) which is the obligation on panic paths.
  Takes [post_pred] ([Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop])
  which is any postcondition implied by [lvv_post].
*)
Local Lemma lvv_vc
    (panic_ok : Prop)
    (post_pred : Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop) :
  (forall args heap result post_heap,
    lvv_post args heap result post_heap -> post_pred args heap result post_heap) ->
  GoEffectsExt.program_vc_h
    (GoEffects.program body)
    (EntryHeap.with_entry body lvv_pre post_pred rh_specs)
    panic_ok true 5 lvv_invs
    (E.functions (GoEffects.program body)).
Proof.
  intros Himp.
  cbn [GoEffectsExt.program_vc_h GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsExt.fn_vc_h, lvv_invs.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb].
  split; [reflexivity |].
  intros args arg_vals init_env Hargs Hprep heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let Hvs := fresh "Hvs" in
  step_lvv_prefix Hargs Hprep Hpre Hvs
    ltac:(cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split;
          [ reflexivity
          | apply Himp; unfold lvv_post; rewrite res_bool;
            repeat split; intros; discriminate ]);
  intros loop_env loop_heap
    (blk1 & off1 & len1 & cap1 & idx & Hver & Hix & Hlen1 & Hle1 & Hlt1 &
     Hrng1 & Hins1 & Hidx1 & H0pos1 & Hinv & Htmps) _.
  let vp := fresh "vp" in
  let vc := fresh "vc" in
  step_lvv_iter blk1 off1 len1 idx loop_heap Hver Hix Hins1 Htmps vp vc
    ltac:(cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split;
          [ reflexivity
          | apply Himp; unfold lvv_post; rewrite res_bool;
            split;
            [ intros _ Hcontra; discriminate
            | split; intros Hcontra; discriminate ] ])
    ltac:(cbn [GoEffects.on_break];
          step1;
          cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split;
          [ reflexivity
          | apply Himp; unfold lvv_post, Sem.hseq; rewrite res_bool, Hvs;
            unfold Sem.local_hseq, Sem.hseq in Hlen1, H0pos1, Hinv;
            cbn [H.lookup String.eqb Ascii.eqb Bool.eqb] in Hlen1, H0pos1, Hinv;
            split;
            [ intros; lia
            | split;
              [ intros _; split; lia
              | let kk := fresh "kk" in
                let Hkk := fresh "Hkk" in
                intros _ kk Hkk; apply Hinv; lia ] ] ]).
  exists blk1, off1, len1, cap1, (idx + 1).
  repeat match goal with |- _ /\ _ => split end.
  - lup.
    exact Hver.
  - lup.
    reflexivity.
  - exact Hlen1.
  - exact Hle1.
  - exact Hlt1.
  - lia.
  - lia.
  - exact Hins1.
  - exact Hidx1.
  - exact H0pos1.
  - intros elem_idx Helem.
    destruct (Z.eq_dec elem_idx idx) as [-> | Hneq].
    + rewrite <- (Hidx1 idx ltac:(lia)), <- (Hidx1 (idx - 1) ltac:(lia)).
      fold vc vp.
      lia.
    + apply Hinv.
      lia.
  - unfold lvv_temps.
    repeat match goal with |- _ /\ _ => split end;
    lup;
    eexists;
    first [reflexivity | split; [reflexivity | apply u32_valid; lia]].
Qed.

(**
  [lvv_term] proves termination ([goal_4]) for [lineageVersionsValid] via the decreasing
  loop measure [lvv_meas].
*)
Local Lemma lvv_term : goal_4.
Proof.
  unfold goal_4.
  apply (GoEffectsTotal.terminates_from_heap_of_tvc body _ rh_specs
    lvv_tinvs lvv_meas lvv_ranks).
  cbn [GoEffectsTotal.tprogram_vc GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsTotal.tfn_vc, lvv_tinvs, lvv_meas, lvv_ranks.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb
       GoEffectsTotal.rank_level GoEffectsTotal.rank_measure].
  split; [reflexivity |].
  intros args arg_vals init_env Hargs Hprep heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let Hvs := fresh "Hvs" in
  step_lvv_prefix Hargs Hprep Hpre Hvs ltac:(exact I).
  intros loop_env loop_heap
    (h0_ & blk1 & off1 & len1 & cap1 & idx & Hver & Hix & Hlen1 & Hle1 & Hlt1 &
     Hrng1 & Hins1 & Hidx1 & H0pos1 & Hinv & Htmps) _.
  split.
  - unfold Sem.local_hseq, Sem.hseq.
    rewrite Hver.
    rewrite (rh_hseq_length_hdr _ _ blk1 off1 len1 cap1
      (hdr_opt_of blk1 off1 len1 cap1 Hle1 Hlt1)).
    rewrite (lint_v _ _ _ Hix).
    lia.
  - let vp := fresh "vp" in
    let vc := fresh "vc" in
    step_lvv_iter blk1 off1 len1 idx loop_heap Hver Hix Hins1 Htmps vp vc
      ltac:(exact I)
      ltac:(cbn [GoEffects.on_break]; step1; exact I).
    split.
    + exists h0_, blk1, off1, len1, cap1, (idx + 1).
      repeat match goal with |- _ /\ _ => split end.
      * lup.
        exact Hver.
      * lup.
        reflexivity.
      * exact Hlen1.
      * exact Hle1.
      * exact Hlt1.
      * lia.
      * lia.
      * exact Hins1.
      * exact Hidx1.
      * exact H0pos1.
      * intros elem_idx Helem.
        destruct (Z.eq_dec elem_idx idx) as [-> | Hneq].
        -- rewrite <- (Hidx1 idx ltac:(lia)), <- (Hidx1 (idx - 1) ltac:(lia)).
           fold vc vp.
           lia.
        -- apply Hinv.
           lia.
      * unfold lvv_temps.
        repeat match goal with |- _ /\ _ => split end;
        lup;
        eexists;
        first [reflexivity | split; [reflexivity | apply u32_valid; lia]].
    + unfold Sem.local_hseq, Sem.hseq.
      rewrite (lint_v _ "index" (idx + 1)) by (lup; reflexivity).
      rewrite (lint_v _ "index" idx Hix).
      lup.
      rewrite Hver.
      rewrite (rh_hseq_length_hdr _ _ blk1 off1 len1 cap1
        (hdr_opt_of blk1 off1 len1 cap1 Hle1 Hlt1)).
      lia.
Qed.

(**
  [lvv_both] derives the three postcondition goals together with stuck freedom from
  [lvv_vc].
*)
Local Lemma lvv_both : (goal_0 /\ goal_1 /\ goal_2) /\ nostuck_goal.
Proof.
  destruct (EntryHeap.contract_nostuck body lvv_pre lvv_post rh_specs lvv_invs body_wf
    (lvv_vc True lvv_post (fun _ _ _ _ Hpost => Hpost))) as [Hhoare Hnostuck].
  split.
  - split.
    + intros args heap result post_heap Hpre Hret.
      exact (proj1 (Hhoare args heap result post_heap Hpre Hret)).
    + split; intros args heap result post_heap Hpre Hret.
      * exact (proj1 (proj2 (Hhoare args heap result post_heap Hpre Hret))).
      * exact (proj2 (proj2 (Hhoare args heap result post_heap Hpre Hret))).
  - exact Hnostuck.
Qed.

(**
  [lineageVersionsValid_contract] proves the full contract, panic freedom, and
  termination of [lineageVersionsValid].
*)
Theorem lineageVersionsValid_contract : subject_goal.
Proof.
  destruct lvv_both as [(Hempty_rejected & Hpositive_start & Hconsecutive) _].
  unfold subject_goal.
  split; [exact Hempty_rejected |].
  split; [exact Hpositive_start |].
  split; [exact Hconsecutive |].
  split.
  - exact (EntryHeap.nopanic_of_vc body lvv_pre rh_specs lvv_invs true
      (lvv_vc False _ (fun _ _ _ _ _ => I))).
  - exact lvv_term.
Qed.

(**
  [lineageVersionsValid_contract_nostuck] proves that [lineageVersionsValid] never gets
  stuck under its contract preconditions.
*)
Theorem lineageVersionsValid_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 lvv_both).
Qed.
