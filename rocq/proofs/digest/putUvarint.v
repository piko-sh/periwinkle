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
From RH.Subjects.proofs.digest.putUvarint
  Require Import putUvarint_contract_subject.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [pu_pre] states the entry-heap precondition for [putUvarint].

  Takes [args] ([Sem.args]) which binds [destination] and [value].
  Takes [heap] ([Memory.heap]) which holds the entry heap.
*)
Local Definition pu_pre (args : Sem.args) (heap : Memory.heap) : Prop :=
  True /\
  RSE.length (Sem.hseq heap args "destination") >= 10 /\
  Sem.slice_reg heap args "destination" /\
  RecordValues.slice_register heap args "destination" /\
  Sem.slice_in heap args "destination" 0 256.

(**
  [pu_post] combines both functional postconditions of [putUvarint].

  Takes [args] ([Sem.args]) which binds the entry arguments.
  Takes [entry_heap] ([Memory.heap]) which holds the entry heap.
  Takes [result] ([Sem.result]) which holds the byte count returned.
  Takes [final_heap] ([Memory.heap]) which holds the exit heap.
*)
Local Definition pu_post
  (args : Sem.args)
  (entry_heap : Memory.heap)
  (result : Sem.result)
  (final_heap : Memory.heap) : Prop :=
  (Sem.result_int result >= 1 /\ Sem.result_int result <= 10) /\
  (Sem.int args "value" < 128 -> Sem.result_int result = 1).

(**
  [pu_temps] asserts that the five loop temporaries hold appropriately typed values and
  that the post-loop temporaries are not yet declared.

  Takes [env] ([E.env]) which maps local names to values.
*)
Local Definition pu_temps (env : E.env) : Prop :=
  (exists flag, H.lookup "#t0" env = Some (Memory.Leaf (Core.VBool flag))) /\
  (exists value, H.lookup "#t1" env = Some (Memory.Leaf (Core.VInt value))) /\
  (exists value, H.lookup "#t2" env = Some (Memory.Leaf (Core.VInt value))) /\
  (exists value, H.lookup "#t3" env = Some (Memory.Leaf (Core.VInt value))) /\
  (exists value, H.lookup "#t4" env = Some (Memory.Leaf (Core.VInt value))) /\
  H.lookup "#t5" env = None /\
  H.lookup "#t6" env = None /\
  H.lookup "#t7" env = None.

(**
  [pu_inv] is the loop invariant at the head of the LEB128 encoding loop.

  Takes [entry_env] ([E.env]) which holds the function-entry locals.
  Takes [entry_heap] ([Memory.heap]) which holds the function-entry heap.
  Takes [env] ([E.env]) which holds the current loop-head locals.
  Takes [heap] ([Memory.heap]) which holds the current heap.
*)
Local Definition pu_inv
  (entry_env : E.env)
  (entry_heap : Memory.heap)
  (env : E.env)
  (heap : Memory.heap) : Prop :=
  exists block offset length capacity index current_value,
    H.lookup "destination" env =
      Some (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)) /\
    H.lookup "index" env = Some (Memory.Leaf (Core.VInt index)) /\
    H.lookup "value" env =
      Some (Memory.WordValue (Words.Word Words.Uint64 current_value)) /\
    10 <= Z.of_nat length /\
    (length <= capacity)%nat /\
    Z.of_nat capacity < Core.int64_half /\
    0 <= index < 10 /\
    0 <= current_value < 18446744073709551616 /\
    current_value < 2 ^ (7 * (10 - index)) /\
    (Sem.local_int entry_env "value" < 128 ->
       index = 0 /\ current_value = Sem.local_int entry_env "value") /\
    pu_temps env.

(**
  [pu_invs] attaches [pu_inv] to loop 0 of [putUvarint].

  Takes [fn_name] ([string]) which identifies the function.
  Takes [entry_env] ([E.env]) which holds the entry locals.
  Takes [entry_heap] ([Memory.heap]) which holds the entry heap.
*)
Local Definition pu_invs
  (fn_name : string)
  (entry_env : E.env)
  (entry_heap : Memory.heap) : Sem.invariants :=
  if String.eqb fn_name "putUvarint" then
    [(Sem.loop_of body "putUvarint" 0, pu_inv entry_env entry_heap)]
  else
    [].

(**
  [pu_tinvs] existentially packages [pu_inv] for the termination VC.

  Takes [fn_name] ([string]) which identifies the function.
  Takes [entry_env] ([E.env]) which holds the entry locals.
*)
Local Definition pu_tinvs
  (fn_name : string)
  (entry_env : E.env) : GoEffects.invariants :=
  if String.eqb fn_name "putUvarint" then
    [(Sem.loop_of body "putUvarint" 0,
      fun env heap => exists entry_heap, pu_inv entry_env entry_heap env heap)]
  else
    [].

(**
  [pu_ranks] assigns termination rank 1 to [putUvarint].

  Takes [fn_name] ([string]) which identifies the function.
*)
Local Definition pu_ranks (fn_name : string) : GoEffectsTotal.rank :=
  if String.eqb fn_name "putUvarint" then
    GoEffectsTotal.Rank 1 (fun _ _ => 0)
  else
    GoEffectsTotal.no_rank.

(**
  [pu_meas] gives the loop variant [10 - index].

  Takes [fn_name] ([string]) which identifies the function.
  Takes [entry_env] ([E.env]) which is unused by the state-local variant.
*)
Local Definition pu_meas
  (fn_name : string)
  (entry_env : E.env) : GoEffectsTotal.measures :=
  if String.eqb fn_name "putUvarint" then
    [(Sem.loop_of body "putUvarint" 0,
      fun env _ => 10 - Sem.local_int env "index")]
  else
    [].

(**
  [res_int] extracts an integer return value from a singleton result list.

  Takes [value] ([Z]) which is the returned integer.
*)
Local Lemma res_int :
  forall value,
    Sem.result_int [Memory.Leaf (Core.VInt value)] = value.
Proof.
  reflexivity.
Qed.

(**
  [lint_v] evaluates [Sem.local_int] when an integer local is bound.

  Takes [env] ([E.env]) which holds the locals.
  Takes [name] ([string]) which names the integer local.
  Takes [value] ([Z]) which is its bound integer value.
*)
Local Lemma lint_v :
  forall env name value,
    H.lookup name env = Some (Memory.Leaf (Core.VInt value)) ->
    Sem.local_int env name = value.
Proof.
  intros env name value Hlookup.
  unfold Sem.local_int, GoEffects.local_int, GoEffects.int.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [hdr_raw_of] recovers a concrete slice header from [SliceOps.value_of].

  Takes [block] ([nat]) which identifies the backing block.
  Takes [offset] ([nat]) which is the start index.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
*)
Local Lemma hdr_raw_of :
  forall block offset length capacity,
    SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)) =
    SliceOps.Hdr (Some block) offset length capacity.
Proof.
  intros block offset length capacity.
  unfold SliceOps.hdr_raw, SliceOps.value_of.
  cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
  rewrite String.eqb_refl.
  reflexivity.
Qed.

(**
  [u64_valid] proves that any integer in [[0, 2^64)] satisfies [Words.validb] for
  [Words.Uint64].

  Takes [value] ([Z]) which lies in [0 <= value < 2^64].
*)
Local Lemma u64_valid :
  forall value,
    0 <= value < 18446744073709551616 ->
    Words.validb Words.Uint64 value = true.
Proof.
  intros value Hbound.
  unfold Words.validb, Words.lower_bound, Words.upper_bound, Words.uint64_modulus.
  apply andb_true_iff.
  split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

(**
  [val_u64_valid] lifts [u64_valid] to [Words.value_validb].

  Takes [value] ([Z]) which lies in [0 <= value < 2^64].
*)
Local Lemma val_u64_valid :
  forall value,
    0 <= value < 18446744073709551616 ->
    Words.value_validb
      {| Words.value_kind := Words.Uint64; Words.value_integer := value |} = true.
Proof.
  intros value Hbound.
  unfold Words.value_validb.
  cbn.
  exact (u64_valid value Hbound).
Qed.

(**
  [u64_valid_inv] extracts the [[0, 2^64)] range from [Words.validb].

  Takes [value] ([Z]) which satisfies [Words.validb Words.Uint64 value = true].
*)
Local Lemma u64_valid_inv :
  forall value,
    Words.validb Words.Uint64 value = true ->
    0 <= value < 18446744073709551616.
Proof.
  intros value Hvalid.
  unfold Words.validb, Words.lower_bound, Words.upper_bound, Words.uint64_modulus in Hvalid.
  apply andb_true_iff in Hvalid.
  destruct Hvalid as [Hlo Hhi].
  apply Z.leb_le in Hlo.
  apply Z.ltb_lt in Hhi.
  lia.
Qed.

(**
  [cmp_u64] reduces [Operations.compare] on in-range 64-bit unsigned words.

  Takes [op] ([Operations.cmp_op]) which selects the comparison operator.
  Takes [left] ([Z]) which is the left unsigned operand.
  Takes [right] ([Z]) which is the right unsigned operand.
*)
Local Lemma cmp_u64 :
  forall op left right,
    0 <= left < 18446744073709551616 ->
    0 <= right < 18446744073709551616 ->
    Operations.compare op
      (Words.Word Words.Uint64 left)
      (Words.Word Words.Uint64 right) =
    Some (match op with
          | Operations.Eq => Z.eqb left right
          | Operations.Lt => Z.ltb left right
          | Operations.Le => Z.leb left right
          end).
Proof.
  intros op left right Hleft Hright.
  unfold Operations.compare, Operations.compatible, Words.value_validb.
  cbn.
  rewrite (u64_valid _ Hleft), (u64_valid _ Hright).
  reflexivity.
Qed.

(**
  [shiftr_u64_7] evaluates a 7-bit unsigned right shift on a [uint64] word.

  Takes [value] ([Z]) which lies in [0 <= value < 2^64].
*)
Local Lemma shiftr_u64_7 :
  forall value,
    0 <= value < 18446744073709551616 ->
    Operations.shift Operations.Right (Words.Word Words.Uint64 value) 7 =
    Operations.ShiftValue (Words.Word Words.Uint64 (Z.shiftr value 7)).
Proof.
  intros value Hbound.
  unfold Operations.shift, Words.value_validb, Words.of_Z.
  cbn -[Z.shiftr Words.validb].
  rewrite (u64_valid value Hbound).
  cbn -[Z.shiftr].
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 7) with 128.
  assert (Hdiv : 0 <= value / 128 < 18446744073709551616).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  rewrite Words.normalize_uint64_small by (unfold Words.uint64_modulus; exact Hdiv).
  reflexivity.
Qed.

(**
  [shiftr_7_pow_bound] proves that shifting right by 7 bits shrinks the remaining
  power-of-two capacity by [2^7 = 128].

  Takes [value] ([Z]) which is non-negative and below [2 ^ (7 * (10 - index))].
  Takes [index] ([Z]) which lies in [0 <= index < 9].
*)
Local Lemma shiftr_7_pow_bound :
  forall value index,
    0 <= value ->
    0 <= index < 9 ->
    value < 2 ^ (7 * (10 - index)) ->
    0 <= Z.shiftr value 7 < 2 ^ (7 * (10 - (index + 1))).
Proof.
  intros value index Hnonneg Hidx Hlt.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 7) with 128.
  split; [apply Z.div_pos; lia |].
  apply Z.div_lt_upper_bound; [lia |].
  replace (7 * (10 - index)) with (7 + 7 * (10 - (index + 1))) in Hlt by lia.
  rewrite Z.pow_add_r in Hlt by lia.
  change (2 ^ 7) with 128 in Hlt.
  lia.
Qed.

(**
  [shiftr_7_u64_bound] preserves the 64-bit unsigned range under [>> 7].

  Takes [value] ([Z]) which lies in [0 <= value < 2^64].
*)
Local Lemma shiftr_7_u64_bound :
  forall value,
    0 <= value < 18446744073709551616 ->
    0 <= Z.shiftr value 7 < 18446744073709551616.
Proof.
  intros value Hbound.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 7) with 128.
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

(**
  [lor_byte_128_bound] proves that setting the continuation bit [0x80] on a byte keeps
  it within [[0, 256)].

  Takes [byte_val] ([Z]) which lies in [0 <= byte_val < 256].
*)
Local Lemma lor_byte_128_bound :
  forall byte_val,
    0 <= byte_val < 256 ->
    0 <= Z.lor byte_val 128 < 256.
Proof.
  intros byte_val Hbound.
  assert (Hnn : 0 <= Z.lor byte_val 128) by (apply Z.lor_nonneg; lia).
  split; [exact Hnn |].
  assert (Hdiv : Z.lor byte_val 128 / 256 = 0).
  { change 256 with (2 ^ 8).
    rewrite <- Z.shiftr_div_pow2 by lia.
    apply Z.bits_inj'.
    intros bit Hbit.
    rewrite Z.shiftr_spec, Z.lor_spec, Z.bits_0 by lia.
    replace (Z.testbit byte_val (bit + 8)) with false.
    - replace (Z.testbit 128 (bit + 8)) with false; [reflexivity |].
      symmetry.
      replace (Z.testbit 128 (bit + 8)) with (Z.testbit (Z.shiftr 128 8) bit)
        by (rewrite Z.shiftr_spec by lia; reflexivity).
      vm_compute.
      apply Z.bits_0.
    - symmetry.
      replace (Z.testbit byte_val (bit + 8)) with (Z.testbit (Z.shiftr byte_val 8) bit)
        by (rewrite Z.shiftr_spec by lia; reflexivity).
      rewrite Z.shiftr_div_pow2 by lia.
      change (2 ^ 8) with 256.
      rewrite Z.div_small by lia.
      apply Z.bits_0. }
  pose proof (Z.div_mod (Z.lor byte_val 128) 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.lor byte_val 128) 256 ltac:(lia)).
  lia.
Qed.

(**
  [index_lt_9_of_ge_128] proves that if [value >= 128] and [value < 2 ^ (7 * (10 -
  index))], then [index < 9].

  Takes [value] ([Z]) which is at least 128.
  Takes [index] ([Z]) which lies in [0 <= index < 10].
*)
Local Lemma index_lt_9_of_ge_128 :
  forall value index,
    128 <= value ->
    0 <= index < 10 ->
    value < 2 ^ (7 * (10 - index)) ->
    index < 9.
Proof.
  intros value index Hge Hidx Hlt.
  destruct (Z.eq_dec index 9) as [-> | Hneq]; [| lia].
  change (2 ^ (7 * (10 - 9))) with 128 in Hlt.
  lia.
Qed.

(**
  [prim4_asgn] discharges an assignment statement under [GoEffectsExt.prim4].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness mode.
  Takes [level] ([nat]) which is the effect level (at least 4).
  Takes [name] ([string]) which is the assigned local.
  Takes [rhs] ([E.expr]) which is the right-hand expression.
  Takes [value] ([Memory.mem_value]) which is the evaluated value.
  Takes [post] ([GoEffects.outcome_post]) which is the continuation.
  Takes [env] ([E.env]) which is the pre-state environment.
  Takes [env_after] ([E.env]) which is the updated environment.
  Takes [heap] ([Memory.heap]) which is the unchanged heap.
*)
Local Lemma prim4_asgn :
  forall prog panic_prop strict level name rhs value post env env_after heap,
    (4 <= level)%nat ->
    E.eval_expr prog rhs env = Some value ->
    StringOps4.assign_local name value env = Some env_after ->
    GoEffects.on_normal post env_after heap ->
    GoEffectsExt.prim4 prog panic_prop strict level
      (H.HAssign name (E.lower_expr prog env rhs)) post env heap.
Proof.
  intros prog panic_prop strict level name rhs value post env env_after heap
         Hlevel Heval Hassign Hpost.
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec,
         StringOps4.heap_execute, StringOps4.write_register, E.lower_expr.
  rewrite (proj2 (Nat.leb_le 4 level) Hlevel), Heval.
  cbn [H.eval_expr].
  rewrite Hassign.
  exact Hpost.
Qed.

(**
  [sc_own] resolves the [#slice.own] intrinsic in [putUvarint].
*)
Local Lemma sc_own :
  SliceOps.slice_call (GoEffects.program body) "#slice.own" = Some SliceOps.Own.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_put] resolves the [#slice.set] intrinsic in [putUvarint].
*)
Local Lemma sc_put :
  SliceOps.slice_call (GoEffects.program body) "#slice.set" = Some SliceOps.Put.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_wrap8] resolves the [#byte.wrap] intrinsic in [putUvarint].
*)
Local Lemma sc_wrap8 :
  StringOps2.string_call (GoEffects.program body) "#byte.wrap" = Some StringOps2.Wrap8.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_wrap8_not_slice] notes that [#byte.wrap] is not a slice intrinsic.
*)
Local Lemma sc_wrap8_not_slice :
  SliceOps.slice_call (GoEffects.program body) "#byte.wrap" = None.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_wrap8_not_str1] notes that [#byte.wrap] is not a string1 intrinsic.
*)
Local Lemma sc_wrap8_not_str1 :
  StringOps.string_call (GoEffects.program body) "#byte.wrap" = None.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_wrap8_not_str3] notes that [#byte.wrap] is not a string3 intrinsic.
*)
Local Lemma sc_wrap8_not_str3 :
  StringOps3.string_call (GoEffects.program body) "#byte.wrap" = None.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_or8_not_slice] notes that [#byte.or] is not a slice intrinsic.
*)
Local Lemma sc_or8_not_slice :
  SliceOps.slice_call (GoEffects.program body) "#byte.or" = None.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_or8] resolves the [#byte.or] intrinsic in [putUvarint].
*)
Local Lemma sc_or8 :
  StringOps3.string_call (GoEffects.program body) "#byte.or" = Some StringOps3.Or8.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [twp_assoc] re-associates sequential composition inside [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([GoEffects.specs]) which holds callee summaries.
  Takes [ranks] ([GoEffectsTotal.ranks]) which assigns termination ranks.
  Takes [level] ([nat]) which is the effect level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which holds loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which holds loop variants.
  Takes [first] ([E.stmt]) which is the first statement.
  Takes [second] ([E.stmt]) which is the second statement.
  Takes [third] ([E.stmt]) which is the third statement.
  Takes [post] ([GoEffects.outcome_post]) which is the normal continuation.
  Takes [ret_post] ([GoEffects.ret_post]) which is the return continuation.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Lemma twp_assoc :
  forall prog specs ranks level bound invs meas first second third post ret_post env heap,
    GoEffectsTotal.twp prog specs ranks level bound invs meas
      (E.HSeq first (E.HSeq second third)) post ret_post env heap ->
    GoEffectsTotal.twp prog specs ranks level bound invs meas
      (E.HSeq (E.HSeq first second) third) post ret_post env heap.
Proof.
  intros prog specs ranks level bound invs meas first second third post ret_post env
    heap Hgoal.
  exact Hgoal.
Qed.

(**
  [asgn_none] simplifies [StringOps4.assign_local] when introducing a fresh local not
  yet present in [env].

  Takes [name] ([string]) which names the new local.
  Takes [value] ([Memory.mem_value]) which is the assigned value.
  Takes [env] ([E.env]) which does not yet bind [name].
*)
Local Lemma asgn_none :
  forall name value env,
    H.lookup name env = None ->
    StringOps4.assign_local name value env = Some (H.update name value env).
Proof.
  intros name value env Hlookup.
  unfold StringOps4.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [asgn_none_h] simplifies [H.assign_local] when introducing a fresh local.

  Takes [name] ([string]) which names the new local.
  Takes [value] ([Memory.mem_value]) which is the assigned value.
  Takes [env] ([E.env]) which does not yet bind [name].
*)
Local Lemma asgn_none_h :
  forall name value env,
    H.lookup name env = None ->
    H.assign_local name value env = Some (H.update name value env).
Proof.
  intros name value env Hlookup.
  unfold H.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [asgn_i] simplifies [StringOps4.assign_local] for an integer local.

  Takes [name] ([string]) which names the local.
  Takes [value] ([Z]) which is the new integer value.
  Takes [env] ([E.env]) which already binds [name] to an integer.
*)
Local Lemma asgn_i :
  forall name value env,
    (exists prior, H.lookup name env = Some (Memory.Leaf (Core.VInt prior))) ->
    StringOps4.assign_local name (Memory.Leaf (Core.VInt value)) env =
    Some (H.update name (Memory.Leaf (Core.VInt value)) env).
Proof.
  intros name value env [prior Hlookup].
  unfold StringOps4.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [asgn_i_h] simplifies [H.assign_local] for an integer local.

  Takes [name] ([string]) which names the local.
  Takes [value] ([Z]) which is the new integer value.
  Takes [env] ([E.env]) which already binds [name] to an integer.
*)
Local Lemma asgn_i_h :
  forall name value env,
    (exists prior, H.lookup name env = Some (Memory.Leaf (Core.VInt prior))) ->
    H.assign_local name (Memory.Leaf (Core.VInt value)) env =
    Some (H.update name (Memory.Leaf (Core.VInt value)) env).
Proof.
  intros name value env [prior Hlookup].
  unfold H.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [asgn_b_h] simplifies [H.assign_local] for a boolean local.

  Takes [name] ([string]) which names the local.
  Takes [flag] ([bool]) which is the new boolean value.
  Takes [env] ([E.env]) which already binds [name] to a boolean.
*)
Local Lemma asgn_b_h :
  forall name flag env,
    (exists prior, H.lookup name env = Some (Memory.Leaf (Core.VBool prior))) ->
    H.assign_local name (Memory.Leaf (Core.VBool flag)) env =
    Some (H.update name (Memory.Leaf (Core.VBool flag)) env).
Proof.
  intros name flag env [prior Hlookup].
  unfold H.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [asgn_u64_h] simplifies [H.assign_local] for a [uint64] local.

  Takes [name] ([string]) which names the local.
  Takes [value] ([Z]) which is the new unsigned 64-bit integer.
  Takes [env] ([E.env]) which already binds [name] to a valid [uint64].
*)
Local Lemma asgn_u64_h :
  forall name value env,
    (exists prior,
       H.lookup name env = Some (Memory.WordValue (Words.Word Words.Uint64 prior)) /\
       Words.validb Words.Uint64 prior = true) ->
    Words.validb Words.Uint64 value = true ->
    H.assign_local name (Memory.WordValue (Words.Word Words.Uint64 value)) env =
    Some (H.update name (Memory.WordValue (Words.Word Words.Uint64 value)) env).
Proof.
  intros name value env [prior [Hlookup Hprior]] Hval.
  unfold H.assign_local.
  rewrite Hlookup.
  unfold StringOps4.H.same_shape, Words.value_validb.
  cbn.
  rewrite Hprior, Hval.
  reflexivity.
Qed.

(**
  [own_dest] evaluates [#slice.own] on a non-nil or nil destination slice.

  Takes [gen] ([SliceOps.growth]) which supplies fresh allocation tokens.
  Takes [slice_val] ([Memory.mem_value]) which is the entry slice value.
  Takes [heap] ([Memory.heap]) which is the entry heap.
*)
Local Lemma own_dest :
  forall gen slice_val heap,
    (exists block offset length capacity,
       SliceOps.hdr_opt slice_val = Some (block, offset, length, capacity) /\
       (length <= capacity)%nat /\
       Z.of_nat capacity < Core.int64_half) \/
    (SliceOps.hdr_opt slice_val = None /\ slice_val = Memory.InterfaceValue None) ->
    exists block offset length capacity heap_after,
      SliceOps.eval gen SliceOps.Own [slice_val] heap =
        SliceOps.Values
          [SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)]
          heap_after /\
      Z.of_nat length = RSE.length (GoSlices.hseq_of heap (Some slice_val)) /\
      (length <= capacity)%nat /\
      Z.of_nat capacity < Core.int64_half.
Proof.
  intros gen slice_val heap
         [(block & offset & length & capacity & Hhdr & Hle & Hlt) | [Hhdr Hnil]].
  - exists block, offset, length, capacity, heap.
    rewrite (rh_slice_own_hdr gen slice_val heap block offset length capacity Hhdr).
    rewrite (rh_hseq_length_hdr heap slice_val block offset length capacity Hhdr).
    split; [reflexivity |].
    split; [reflexivity |].
    split; [exact Hle | exact Hlt].
  - subst slice_val.
    exists (List.length heap), 0%nat, 0%nat, 0%nat, (heap ++ [SliceOps.block []])%list.
    rewrite rh_slice_own_nil, rh_hseq_length_nil.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [lia | unfold Core.int64_half; lia].
Qed.

(**
  [lup_eq] simplifies [H.lookup] after updating the same variable.

  Takes [name] ([string]) which is the looked-up variable.
  Takes [value] ([Memory.mem_value]) which is the written value.
  Takes [env] ([E.env]) which is the underlying environment.
*)
Local Lemma lup_eq :
  forall name value env,
    H.lookup name (H.update name value env) = Some value.
Proof.
  intros name value env.
  rewrite GoEffects.lookup_update, String.eqb_refl.
  reflexivity.
Qed.

(**
  [lup_neq] skips [H.update] when the variable names differ.

  Takes [name] ([string]) which is the looked-up variable.
  Takes [other] ([string]) which is the updated variable.
  Takes [value] ([Memory.mem_value]) which is the written value.
  Takes [env] ([E.env]) which is the underlying environment.
*)
Local Lemma lup_neq :
  forall name other value env,
    String.eqb name other = false ->
    H.lookup name (H.update other value env) = H.lookup name env.
Proof.
  intros name other value env Hneq.
  rewrite GoEffects.lookup_update, Hneq.
  reflexivity.
Qed.

(**
  [hide1] abstracts a subterm so [cbn] does not unfold continuations.

  Takes [T] ([Type]) which is the type of the abstracted subterm.
  Takes [pred] ([T -> Prop]) which is the goal predicate.
  Takes [term] ([T]) which is the term to abstract.
*)
Local Lemma hide1 :
  forall {T : Type} (pred : T -> Prop) (term : T),
    (forall fresh_term, fresh_term = term -> pred fresh_term) ->
    pred term.
Proof.
  intros T pred term Hgoal.
  exact (Hgoal term eq_refl).
Qed.

(**
  [scbn] simplifies one straight-line primitive step without unfolding lookups.
*)
Local Ltac scbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results
       StringOps4.heap_execute StringOps4.write_register
       StringOps4.assign_results StringOps4.assign_local
       StringOps2.eval StringOps3.eval StringOps3.byte_binary StringOps3.vint
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr
       Core.eval_bin option_map Nat.leb Nat.eqb
       Memory.value_valid Words.value_validb Words.of_Z
       SliceOps.vint H.assign_local
       Numeric.eval Numeric.integer Numeric.converted Numeric.lift_word
       Operations.compare Operations.eval_binary Operations.compatible
       Words.value_kind Words.value_integer Words.kind_eqb andb orb].

(**
  [lcbn] simplifies one step including concrete environment lookups.
*)
Local Ltac lcbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results
       StringOps4.heap_execute StringOps4.write_register
       StringOps4.assign_results StringOps4.assign_local
       StringOps2.eval StringOps3.eval StringOps3.byte_binary StringOps3.vint
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr
       Core.eval_bin option_map Nat.leb Nat.eqb
       Memory.value_valid Words.value_validb Words.of_Z
       SliceOps.vint H.assign_local
       Numeric.eval Numeric.integer Numeric.converted Numeric.lift_word
       Operations.compare Operations.eval_binary Operations.compatible
       Words.value_kind Words.value_integer Words.kind_eqb
       andb orb H.lookup H.update String.eqb Ascii.eqb Bool.eqb].

(**
  [lup] reduces nested [H.lookup]/[H.update] chains.
*)
Local Ltac lup :=
  repeat match goal with
  | |- context [H.lookup ?name (H.update ?other ?val ?env)] =>
      first
        [ rewrite (lup_eq name val env)
        | rewrite (lup_neq name other val env) by (vm_compute; reflexivity) ]
  end.

(**
  [reassoc] right-associates sequential compositions for stepping.
*)
Local Ltac reassoc :=
  repeat match goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply twp_assoc
  end.

(**
  [step_with] advances one [wp] or [twp] statement while hiding continuations.
*)
Local Ltac step_with tac :=
  reassoc;
  lazymatch goal with
  | |- GoEffectsExt.wp ?p ?sp ?Pn ?st ?lv ?iv ?s ?Q ?R ?rho ?h =>
      let q := fresh "q" in
      let Hq := fresh "Hq" in
      let rr := fresh "rr" in
      let Hrr := fresh "Hrr" in
      refine (hide1 (fun q => GoEffectsExt.wp p sp Pn st lv iv s q R rho h) Q _);
      intros q Hq;
      refine (hide1 (fun rr => GoEffectsExt.wp p sp Pn st lv iv s q rr rho h) R _);
      intros rr Hrr;
      (lazymatch s with
       | E.HSeq (E.HIf ?c ?t ?e) ?s2 =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1
             (fun r => GoEffectsExt.wp p sp Pn st lv iv
               (E.HSeq (E.HIf c t e) r) q rr rho h) s2 _);
           intros r Hr;
           refine (hide1
             (fun bt => GoEffectsExt.wp p sp Pn st lv iv
               (E.HSeq (E.HIf c bt e) r) q rr rho h) t _);
           intros bt Ht;
           refine (hide1
             (fun be => GoEffectsExt.wp p sp Pn st lv iv
               (E.HSeq (E.HIf c bt be) r) q rr rho h) e _);
           intros be He;
           cbn [GoEffectsExt.wp];
           tac;
           subst bt be r
       | E.HSeq (E.HFor ?c ?b ?po) ?s2 =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bb := fresh "bb" in
           let Hb := fresh "Hb" in
           let bp := fresh "bp" in
           let Hp := fresh "Hp" in
           refine (hide1
             (fun r => GoEffectsExt.wp p sp Pn st lv iv
               (E.HSeq (E.HFor c b po) r) q rr rho h) s2 _);
           intros r Hr;
           refine (hide1
             (fun bb => GoEffectsExt.wp p sp Pn st lv iv
               (E.HSeq (E.HFor c bb po) r) q rr rho h) b _);
           intros bb Hb;
           refine (hide1
             (fun bp => GoEffectsExt.wp p sp Pn st lv iv
               (E.HSeq (E.HFor c bb bp) r) q rr rho h) po _);
           intros bp Hp;
           cbn [GoEffectsExt.wp];
           subst bb bp r
       | E.HSeq ?s1 ?s2 =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           refine (hide1
             (fun r => GoEffectsExt.wp p sp Pn st lv iv (E.HSeq s1 r) q rr rho h)
             s2 _);
           intros r Hr;
           cbn [GoEffectsExt.wp];
           tac;
           subst r
       | E.HIf ?c ?t ?e =>
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1
             (fun bt => GoEffectsExt.wp p sp Pn st lv iv (E.HIf c bt e) q rr rho h)
             t _);
           intros bt Ht;
           refine (hide1
             (fun be => GoEffectsExt.wp p sp Pn st lv iv (E.HIf c bt be) q rr rho h)
             e _);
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
  | |- GoEffectsTotal.twp ?p ?sp ?rk ?lv ?bd ?iv ?ms ?s ?Q ?R ?rho ?h =>
      let q := fresh "q" in
      let Hq := fresh "Hq" in
      let rr := fresh "rr" in
      let Hrr := fresh "Hrr" in
      refine (hide1 (fun q => GoEffectsTotal.twp p sp rk lv bd iv ms s q R rho h) Q _);
      intros q Hq;
      refine (hide1 (fun rr => GoEffectsTotal.twp p sp rk lv bd iv ms s q rr rho h) R _);
      intros rr Hrr;
      (lazymatch s with
       | E.HSeq (E.HIf ?c ?t ?e) ?s2 =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1
             (fun r => GoEffectsTotal.twp p sp rk lv bd iv ms
               (E.HSeq (E.HIf c t e) r) q rr rho h) s2 _);
           intros r Hr;
           refine (hide1
             (fun bt => GoEffectsTotal.twp p sp rk lv bd iv ms
               (E.HSeq (E.HIf c bt e) r) q rr rho h) t _);
           intros bt Ht;
           refine (hide1
             (fun be => GoEffectsTotal.twp p sp rk lv bd iv ms
               (E.HSeq (E.HIf c bt be) r) q rr rho h) e _);
           intros be He;
           cbn [GoEffectsTotal.twp];
           tac;
           subst bt be r
       | E.HSeq (E.HFor ?c ?b ?po) ?s2 =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bb := fresh "bb" in
           let Hb := fresh "Hb" in
           let bp := fresh "bp" in
           let Hp := fresh "Hp" in
           refine (hide1
             (fun r => GoEffectsTotal.twp p sp rk lv bd iv ms
               (E.HSeq (E.HFor c b po) r) q rr rho h) s2 _);
           intros r Hr;
           refine (hide1
             (fun bb => GoEffectsTotal.twp p sp rk lv bd iv ms
               (E.HSeq (E.HFor c bb po) r) q rr rho h) b _);
           intros bb Hb;
           refine (hide1
             (fun bp => GoEffectsTotal.twp p sp rk lv bd iv ms
               (E.HSeq (E.HFor c bb bp) r) q rr rho h) po _);
           intros bp Hp;
           cbn [GoEffectsTotal.twp];
           subst bb bp r
       | E.HSeq ?s1 ?s2 =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           refine (hide1
             (fun r => GoEffectsTotal.twp p sp rk lv bd iv ms (E.HSeq s1 r) q rr rho h)
             s2 _);
           intros r Hr;
           cbn [GoEffectsTotal.twp];
           tac;
           subst r
       | E.HIf ?c ?t ?e =>
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1
             (fun bt => GoEffectsTotal.twp p sp rk lv bd iv ms (E.HIf c bt e) q rr rho h)
             t _);
           intros bt Ht;
           refine (hide1
             (fun be => GoEffectsTotal.twp p sp rk lv bd iv ms (E.HIf c bt be) q rr rho h)
             e _);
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
  | |- match ?X with _ => _ end =>
      fail 1 "PU_MATCH_HEAD:" X
  | |- ?G =>
      fail 1 "PU_STEP_FAIL:" G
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
  [scall] advances one intrinsic call using rewrite lemma [lem] and [scbn].

  Takes [lem] which identifies the slice intrinsic being called.
*)
Local Ltac scall lem := step_with ltac:(rewrite lem; scbn).

(**
  [lcall] advances one intrinsic call using rewrite lemma [lem] and [lcbn].

  Takes [lem] which identifies the slice intrinsic being called.
*)
Local Ltac lcall lem := step_with ltac:(rewrite lem; lcbn).

(**
  [astep] steps an assignment statement using [prim4_asgn].
*)
Local Ltac astep trhs tlhs :=
  step_with ltac:(idtac);
  eapply prim4_asgn;
  [ cbv [GoEffectsTotal.top_level]; lia
  | cbn [E.eval_expr Core.eval_bin option_map]; lup; trhs
  | tlhs
  | cbn [GoEffects.on_normal] ].

(**
  [step_pu_prefix] symbolically executes from function entry to the loop head of
  [putUvarint], establishing the initial invariant.
*)
Local Ltac step_pu_prefix Hargs Hprep Hpre entry_heap Hdest Hval :=
  let vdest := fresh "vdest" in
  let vval := fresh "vval" in
  let Hvm := fresh "Hvm" in
  let Hvm_d := fresh "Hvm_d" in
  let Hvm_v := fresh "Hvm_v" in
  let wv := fresh "wv" in
  let kw := fresh "kw" in
  let init_val := fresh "init_val" in
  let Hlen_ge := fresh "Hlen_ge" in
  let Hreg := fresh "Hreg" in
  let Hord := fresh "Hord" in
  let g1 := fresh "g1" in
  let block := fresh "block" in
  let offset := fresh "offset" in
  let length := fresh "length" in
  let capacity := fresh "capacity" in
  let h1 := fresh "h1" in
  let Hown := fresh "Hown" in
  let Hlen := fresh "Hlen" in
  let Hle := fresh "Hle" in
  let Hlt := fresh "Hlt" in
  let inner := fresh "inner" in
  let Hvsx := fresh "Hvsx" in
  let Hvx := fresh "Hvx" in
  let Hsh := fresh "Hsh" in
  let Hval_rng := fresh "Hval_rng" in
  cbn [GoEffects.arg_values] in Hargs;
  destruct (H.lookup "destination" _) as [vdest|] eqn:Hdest;
  cbn in Hargs;
  [| discriminate];
  destruct (H.lookup "value" _) as [vval|] eqn:Hval;
  cbn in Hargs;
  [| discriminate];
  injection Hargs as <-;
  unfold E.prepare_function in Hprep;
  cbn [body Sem.mk_func GoEffects.program exported_program E.functions
       H.lookup String.eqb Ascii.eqb Bool.eqb] in Hprep;
  match type of Hprep with
  | context [E.function_metadata_valid ?p ?f] =>
      replace (E.function_metadata_valid p f) with true in Hprep
        by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  replace (H.values_match [] []) with true in Hprep by reflexivity;
  destruct (H.values_match [vdest; vval] [Memory.Interface; Memory.Word Words.Uint64]) eqn:Hvm;
  [| discriminate];
  cbn [H.values_match] in Hvm;
  apply andb_true_iff in Hvm;
  destruct Hvm as [Hvm_d Hvm];
  apply andb_true_iff in Hvm;
  destruct Hvm as [Hvm_v _];
  destruct vval;
  try (cbn [Memory.typed] in Hvm_v; discriminate);
  match goal with
  | wv : Words.value |- _ => destruct wv as [kw init_val]
  end;
  destruct kw;
  try (cbn [Memory.typed Words.value_validb Words.value_kind Words.kind_eqb] in Hvm_v;
       discriminate);
  cbn [Memory.typed Words.value_validb Words.value_kind Words.kind_eqb
       Words.value_integer andb] in Hvm_v;
  assert (Hval_rng : 0 <= init_val < 18446744073709551616)
    by exact (u64_valid_inv init_val Hvm_v);
  inversion Hprep;
  subst;
  clear Hprep;
  destruct Hpre as [_ [Hlen_ge [Hreg _]]];
  rh_entry_slice;
  assert (Hord :
    (exists block0 offset0 length0 capacity0,
       SliceOps.hdr_opt vdest = Some (block0, offset0, length0, capacity0) /\
       (length0 <= capacity0)%nat /\
       Z.of_nat capacity0 < Core.int64_half) \/
    (SliceOps.hdr_opt vdest = None /\ vdest = Memory.InterfaceValue None))
    by (match goal with
        | Hs : _ \/ _ |- _ =>
            destruct Hs as [(b0 & o0 & l0 & c0 & Hhdr & _ & _ & Hle0 & Hlt0) | [Hhdr Hnil]];
            [left; exists b0, o0, l0, c0; auto | right; auto]
        end);
  lcall sc_own;
  unfold GoEffectsExt.swp5;
  intro g1;
  destruct (own_dest g1 vdest entry_heap Hord)
    as (block & offset & length & capacity & h1 & Hown & Hlen & Hle & Hlt);
  rewrite Hown;
  clear Hown;
  lcbn;
  destruct (EntryHeap.typed_interface_inv vdest Hvm_d) as [inner [Hvsx Hvx]];
  assert (Hsh :
    StringOps4.H.same_shape vdest
      (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)) = true)
    by (rewrite Hvsx;
        unfold StringOps4.H.same_shape;
        cbn in Hvx |- *;
        rewrite Hvx;
        reflexivity);
  rewrite Hsh;
  lcbn;
  repeat match goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HFor _ _ _) _) _ _ _ _ => fail 1
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HFor _ _ _) _) _ _ _ _ => fail 1
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HFor _ _ _) _ _ _ _ => fail 1
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HFor _ _ _) _ _ _ _ => fail 1
  | |- _ => lstep1
  end;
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
    exists block, offset, length, capacity, 0, init_val;
    unfold Sem.local_int, GoEffects.local_int, GoEffects.int;
    cbn [H.lookup String.eqb Ascii.eqb Bool.eqb Words.value_integer];
    repeat match goal with
    | |- _ /\ _ => split
    end;
    [ reflexivity
    | reflexivity
    | reflexivity
    | unfold Sem.hseq in Hlen_ge; rewrite ?Hdest in Hlen_ge; lia
    | exact Hle
    | exact Hlt
    | lia
    | lia
    | exact (proj1 Hval_rng)
    | exact (proj2 Hval_rng)
    | change (2 ^ (7 * (10 - 0))) with 1180591620717411303424; lia
    | intros _; split; reflexivity
    | unfold pu_temps;
      repeat match goal with
      | |- _ /\ _ => split
      end;
      first [ reflexivity | eexists; reflexivity ] ]
  |].

(**
  [step_pu_iter] symbolically executes one iteration of the LEB128 loop, handling the
  exit branch via [Hbreak].
*)
Local Ltac step_pu_iter
  block1 offset1 length1 index cur_val Hdest1 Hindex Hval1 Hlen1 Hrng1 Hval_rng1 Hpow1
  Htemps Hbreak :=
  let Ht0 := fresh "Ht0" in
  let Ht1 := fresh "Ht1" in
  let Ht2 := fresh "Ht2" in
  let Ht3 := fresh "Ht3" in
  let Ht4 := fresh "Ht4" in
  let Ht5 := fresh "Ht5" in
  let Ht6 := fresh "Ht6" in
  let Ht7 := fresh "Ht7" in
  let Hge := fresh "Hge" in
  let Hidx9 := fresh "Hidx9" in
  cbn [E.eval_expr];
  destruct Htemps as (Ht0 & Ht1 & Ht2 & Ht3 & Ht4 & Ht5 & Ht6 & Ht7);
  step1;
  lup;
  rewrite Hval1;
  scbn;
  rewrite (cmp_u64 Operations.Le 128 cur_val ltac:(lia) Hval_rng1);
  scbn;
  rewrite (asgn_b_h "#t0" (128 <=? cur_val) _ Ht0);
  scbn;
  step1;
  lup;
  scbn;
  destruct (128 <=? cur_val) eqn:Hge;
  [ apply Z.leb_le in Hge | apply Z.leb_gt in Hge; step1; Hbreak ];
  assert (Hidx9 : index < 9)
    by exact (index_lt_9_of_ge_128 cur_val index Hge Hrng1 Hpow1);
  astep
    ltac:(rewrite Hindex; reflexivity)
    ltac:(apply asgn_i; lup; exact Ht1);
  step1;
  lup;
  rewrite Hval1;
  scbn;
  rewrite (val_u64_valid cur_val Hval_rng1);
  scbn;
  rewrite (asgn_i_h "#t2" (Core.normalize64 cur_val)) by (lup; exact Ht2);
  scbn;
  step_with ltac:(rewrite sc_wrap8_not_slice, sc_wrap8_not_str3, sc_wrap8; scbn);
  lup;
  scbn;
  unfold GoEffectsExt.swp2;
  scbn;
  rewrite (asgn_i "#t3" (StringOps2.wrap8 (Core.normalize64 cur_val))) by (lup; exact Ht3);
  scbn;
  step_with ltac:(rewrite sc_or8_not_slice, sc_or8; scbn);
  lup;
  scbn;
  unfold GoEffectsExt.swp3;
  scbn;
  rewrite (asgn_i "#t4" (StringOps3.or8 (StringOps2.wrap8 (Core.normalize64 cur_val)) 128))
    by (lup; exact Ht4);
  scbn;
  scall sc_put;
  lup;
  rewrite Hdest1;
  scbn;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 index) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt index (Z.of_nat length1)) ltac:(lia));
  scbn;
  astep
    ltac:(rewrite Hindex;
          cbn [Core.eval_bin option_map];
          rewrite (Core.normalize64_identity (index + 1))
            by (unfold Core.signed64, Core.int64_half in *; lia);
          reflexivity)
    ltac:(apply asgn_i;
          lup;
          exists index;
          exact Hindex);
  step1;
  lup;
  rewrite Hval1;
  scbn;
  replace (Memory.scalar_valid Core.TInt (Core.VInt 7)) with true by reflexivity;
  scbn;
  rewrite (shiftr_u64_7 cur_val Hval_rng1);
  scbn;
  rewrite (asgn_u64_h "value" (Z.shiftr cur_val 7))
    by (first
          [ lup;
            exists cur_val;
            split; [exact Hval1 | apply u64_valid; exact Hval_rng1]
          | apply u64_valid; apply shiftr_7_u64_bound; exact Hval_rng1 ]);
  scbn.

(**
  [step_pu_tail] symbolically executes the post-loop final byte write and return
  statement of [putUvarint].
*)
Local Ltac step_pu_tail
  length1 index cur_val Hdest1 Hindex Hval1 Hlen1 Hrng1 Hval_rng1 :=
  cbn [GoEffects.on_break];
  astep
    ltac:(rewrite Hindex; reflexivity)
    ltac:(apply asgn_none; lup; assumption);
  step1;
  lup;
  rewrite Hval1;
  scbn;
  rewrite (val_u64_valid cur_val Hval_rng1);
  scbn;
  rewrite (asgn_none_h "#t6" (Memory.Leaf (Core.VInt (Core.normalize64 cur_val))))
    by (lup; assumption);
  scbn;
  step_with ltac:(rewrite sc_wrap8_not_slice, sc_wrap8_not_str3, sc_wrap8; scbn);
  lup;
  scbn;
  unfold GoEffectsExt.swp2;
  scbn;
  rewrite (asgn_none "#t7"
             (Memory.Leaf (Core.VInt (StringOps2.wrap8 (Core.normalize64 cur_val)))))
    by (lup; assumption);
  scbn;
  scall sc_put;
  lup;
  rewrite Hdest1;
  scbn;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 index) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt index (Z.of_nat length1)) ltac:(lia));
  scbn;
  step1;
  lup;
  rewrite Hindex;
  scbn;
  rewrite (Core.normalize64_identity (index + 1))
    by (unfold Core.signed64, Core.int64_half in *; lia).

(**
  [ret_int_matches] proves that an in-range 64-bit integer matches the single [int]
  return slot of [putUvarint].

  Takes [value] ([Z]) which lies in [-2^63 <= value < 2^63].
*)
Local Lemma ret_int_matches :
  forall value,
    -9223372036854775808 <= value < 9223372036854775808 ->
    GoEffects.H.values_match [Memory.Leaf (Core.VInt value)] [Memory.Scalar Core.TInt] = true.
Proof.
  intros value [Hlo Hhi].
  change ((Memory.scalar_valid Core.TInt (Core.VInt value) && true)%bool = true).
  rewrite andb_true_r.
  exact (GoEffectsExt.scalar_valid_int64_ext value Hlo Hhi).
Qed.

(**
  [pu_vc] proves the partial-correctness and panic-freedom VC for [putUvarint].

  Takes [panic_prop] ([Prop]) which is [True] for functional proofs and [False] for
  panic-freedom.
  Takes [target_post] ([Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop])
  which is implied by [pu_post].
*)
Local Lemma pu_vc :
  forall (panic_prop : Prop)
         (target_post : Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop),
    (forall args entry_heap result final_heap,
       pu_post args entry_heap result final_heap ->
       target_post args entry_heap result final_heap) ->
    GoEffectsExt.program_vc_h
      (GoEffects.program body)
      (EntryHeap.with_entry body pu_pre target_post rh_specs)
      panic_prop true 5 pu_invs (E.functions (GoEffects.program body)).
Proof.
  intros panic_prop target_post Himp.
  cbn [GoEffectsExt.program_vc_h GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsExt.fn_vc_h, pu_invs.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb].
  split; [reflexivity |].
  intros args vals entry_env Hargs Hprep entry_heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let Hdest := fresh "Hdest" in
  let Hval := fresh "Hval" in
  step_pu_prefix Hargs Hprep Hpre entry_heap Hdest Hval.
  intros loop_env loop_heap
         (block1 & offset1 & length1 & capacity1 & index & cur_val &
          Hdest1 & Hindex & Hval1 & Hlen1 & Hcap_le1 & Hlt1 & Hrng1 &
          Hval_rng1 & Hpow1 & Hsmall1 & Htemps) _.
  step_pu_iter
    block1 offset1 length1 index cur_val
    Hdest1 Hindex Hval1 Hlen1 Hrng1 Hval_rng1 Hpow1 Htemps
    ltac:(step_pu_tail length1 index cur_val Hdest1 Hindex Hval1 Hlen1 Hrng1 Hval_rng1;
          cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split; [apply ret_int_matches; lia |];
          apply Himp;
          unfold pu_post, Sem.int, GoEffects.int;
          rewrite res_int, Hval;
          cbn [Words.value_integer];
          split; [lia | intros Hsm; destruct (Hsmall1 Hsm) as [Hiz _]; lia]).
  exists block1, offset1, length1, capacity1, (index + 1), (Z.shiftr cur_val 7).
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - lup.
    exact Hdest1.
  - lup.
    reflexivity.
  - lup.
    reflexivity.
  - exact Hlen1.
  - exact Hcap_le1.
  - exact Hlt1.
  - lia.
  - lia.
  - exact (proj1 (shiftr_7_u64_bound cur_val Hval_rng1)).
  - exact (proj2 (shiftr_7_u64_bound cur_val Hval_rng1)).
  - exact (proj2 (shiftr_7_pow_bound cur_val index (proj1 Hval_rng1) ltac:(lia) Hpow1)).
  - intros Hsm.
    destruct (Hsmall1 Hsm) as [_ Hcv].
    lia.
  - unfold pu_temps.
    repeat match goal with
    | |- _ /\ _ => split
    end;
    lup;
    first [ assumption | eexists; reflexivity ].
Qed.

(**
  [pu_term] certifies termination of [putUvarint] via the variant [10 - index].
*)
Local Lemma pu_term : goal_3.
Proof.
  unfold goal_3.
  apply (GoEffectsTotal.terminates_from_heap_of_tvc
           body _ rh_specs pu_tinvs pu_meas pu_ranks).
  cbn [GoEffectsTotal.tprogram_vc GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsTotal.tfn_vc, pu_tinvs, pu_meas, pu_ranks.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb
       GoEffectsTotal.rank_level GoEffectsTotal.rank_measure].
  split; [reflexivity |].
  intros args vals entry_env Hargs Hprep entry_heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let Hdest := fresh "Hdest" in
  let Hval := fresh "Hval" in
  step_pu_prefix Hargs Hprep Hpre entry_heap Hdest Hval.
  intros loop_env loop_heap
         (entry_heap0 & block1 & offset1 & length1 & capacity1 & index & cur_val &
          Hdest1 & Hindex & Hval1 & Hlen1 & Hcap_le1 & Hlt1 & Hrng1 &
          Hval_rng1 & Hpow1 & Hsmall1 & Htemps) _.
  split.
  - rewrite (lint_v _ _ _ Hindex).
    lia.
  - step_pu_iter
      block1 offset1 length1 index cur_val
      Hdest1 Hindex Hval1 Hlen1 Hrng1 Hval_rng1 Hpow1 Htemps
      ltac:(step_pu_tail length1 index cur_val Hdest1 Hindex Hval1 Hlen1 Hrng1 Hval_rng1;
            exact I).
    split.
    + exists entry_heap0, block1, offset1, length1, capacity1, (index + 1),
             (Z.shiftr cur_val 7).
      repeat match goal with
      | |- _ /\ _ => split
      end.
      * lup.
        exact Hdest1.
      * lup.
        reflexivity.
      * lup.
        reflexivity.
      * exact Hlen1.
      * exact Hcap_le1.
      * exact Hlt1.
      * lia.
      * lia.
      * exact (proj1 (shiftr_7_u64_bound cur_val Hval_rng1)).
      * exact (proj2 (shiftr_7_u64_bound cur_val Hval_rng1)).
      * exact (proj2 (shiftr_7_pow_bound cur_val index (proj1 Hval_rng1) ltac:(lia) Hpow1)).
      * intros Hsm.
        destruct (Hsmall1 Hsm) as [_ Hcv].
        lia.
      * unfold pu_temps.
        repeat match goal with
        | |- _ /\ _ => split
        end;
        lup;
        first [ assumption | eexists; reflexivity ].
    + rewrite (lint_v _ "index" (index + 1)) by (lup; reflexivity).
      rewrite (lint_v _ "index" index Hindex).
      lia.
Qed.

(**
  [pu_both] bundles both functional postconditions and progress via
  [EntryHeap.contract_nostuck].
*)
Local Lemma pu_both : (goal_0 /\ goal_1) /\ nostuck_goal.
Proof.
  destruct (EntryHeap.contract_nostuck
              body pu_pre pu_post rh_specs pu_invs body_wf
              (pu_vc True pu_post (fun _ _ _ _ H => H))) as [Hholds Hnostuck].
  split; [| exact Hnostuck].
  split.
  - intros args entry_heap result final_heap Hpre Hret.
    exact (proj1 (Hholds args entry_heap result final_heap Hpre Hret)).
  - intros args entry_heap result final_heap Hpre Hret.
    exact (proj2 (Hholds args entry_heap result final_heap Hpre Hret)).
Qed.

(**
  [putUvarint_contract] certifies the 1..10 byte length bound, single-byte fast-path
  length, panic-freedom, and termination of [putUvarint].
*)
Theorem putUvarint_contract : subject_goal.
Proof.
  destruct pu_both as [[Hgoal0 Hgoal1] _].
  unfold subject_goal.
  split; [exact Hgoal0 |].
  split; [exact Hgoal1 |].
  split; [exact (EntryHeap.nopanic_of_vc
                   body pu_pre rh_specs pu_invs true
                   (pu_vc False _ (fun _ _ _ _ _ => I))) |].
  exact pu_term.
Qed.

(**
  [putUvarint_contract_nostuck] certifies progress for [putUvarint].
*)
Theorem putUvarint_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 pu_both).
Qed.
