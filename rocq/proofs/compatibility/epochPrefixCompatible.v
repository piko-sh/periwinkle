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
From RH.Subjects.proofs.compatibility.epochPrefixCompatible
  Require Import epochPrefixCompatible_contract_subject.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [epc_pre] states the entry-heap precondition for [epochPrefixCompatible].

  Takes [args] ([Sem.args]) which binds the four [uint32] slice parameters.
  Takes [heap] ([Memory.heap]) which holds the entry heap.
*)
Local Definition epc_pre (args : Sem.args) (heap : Memory.heap) : Prop :=
  RSE.length (Sem.hseq heap args "oldStarts") =
    RSE.length (Sem.hseq heap args "oldEnds") /\
  RSE.length (Sem.hseq heap args "newStarts") =
    RSE.length (Sem.hseq heap args "newEnds") /\
  Sem.slice_reg heap args "oldStarts" /\
  RecordValues.slice_register heap args "oldStarts" /\
  Sem.slice_in heap args "oldStarts" 0 4294967296 /\
  Sem.slice_reg heap args "oldEnds" /\
  RecordValues.slice_register heap args "oldEnds" /\
  Sem.slice_in heap args "oldEnds" 0 4294967296 /\
  Sem.slice_reg heap args "newStarts" /\
  RecordValues.slice_register heap args "newStarts" /\
  Sem.slice_in heap args "newStarts" 0 4294967296 /\
  Sem.slice_reg heap args "newEnds" /\
  RecordValues.slice_register heap args "newEnds" /\
  Sem.slice_in heap args "newEnds" 0 4294967296.

(**
  [epc_post] combines the three functional postconditions of [epochPrefixCompatible].

  Takes [args] ([Sem.args]) which binds the entry arguments.
  Takes [entry_heap] ([Memory.heap]) which holds the entry heap.
  Takes [result] ([Sem.result]) which holds the boolean return value.
  Takes [final_heap] ([Memory.heap]) which holds the exit heap.
*)
Local Definition epc_post
  (args : Sem.args)
  (entry_heap : Memory.heap)
  (result : Sem.result)
  (final_heap : Memory.heap) : Prop :=
  (RSE.length (Sem.hseq entry_heap args "oldStarts") >
     RSE.length (Sem.hseq entry_heap args "newStarts") ->
     Sem.result_bool result <> true) /\
  (RSE.length (Sem.hseq entry_heap args "oldStarts") = 0 ->
     Sem.result_bool result = true) /\
  (Sem.result_bool result = true ->
     RSE.length (Sem.hseq entry_heap args "oldStarts") <=
       RSE.length (Sem.hseq entry_heap args "newStarts") /\
     forall position,
       0 <= position < RSE.length (Sem.hseq entry_heap args "oldStarts") ->
       RSE.index (Sem.hseq entry_heap args "oldStarts") position =
         RSE.index (Sem.hseq entry_heap args "newStarts") position /\
       RSE.index (Sem.hseq entry_heap args "oldEnds") position =
         RSE.index (Sem.hseq entry_heap args "newEnds") position).

(**
  [epc_temps] asserts that every loop temporary holds a value of its lowered type in
  [env].

  Takes [env] ([E.env]) which maps local names to values.
*)
Local Definition epc_temps (env : E.env) : Prop :=
  (exists value, H.lookup "#t2" env = Some (Memory.Leaf (Core.VInt value))) /\
  (exists value,
     H.lookup "#t3" env = Some (Memory.WordValue (Words.Word Words.Uint32 value)) /\
     Words.validb Words.Uint32 value = true) /\
  (exists value, H.lookup "#t4" env = Some (Memory.Leaf (Core.VInt value))) /\
  (exists value,
     H.lookup "#t5" env = Some (Memory.WordValue (Words.Word Words.Uint32 value)) /\
     Words.validb Words.Uint32 value = true) /\
  (exists flag, H.lookup "#t6" env = Some (Memory.Leaf (Core.VBool flag))) /\
  (exists flag, H.lookup "#t12" env = Some (Memory.Leaf (Core.VBool flag))) /\
  (exists value, H.lookup "#t7" env = Some (Memory.Leaf (Core.VInt value))) /\
  (exists value,
     H.lookup "#t8" env = Some (Memory.WordValue (Words.Word Words.Uint32 value)) /\
     Words.validb Words.Uint32 value = true) /\
  (exists value, H.lookup "#t9" env = Some (Memory.Leaf (Core.VInt value))) /\
  (exists value,
     H.lookup "#t10" env = Some (Memory.WordValue (Words.Word Words.Uint32 value)) /\
     Words.validb Words.Uint32 value = true) /\
  (exists flag, H.lookup "#t11" env = Some (Memory.Leaf (Core.VBool flag))).

(**
  [slice_state] records the owned header, length correspondence, [uint32] element
  bounds, and element agreement for one [uint32] slice parameter.

  Takes [name] ([string]) which names the slice parameter.
  Takes [entry_env] ([E.env]) which holds the entry locals.
  Takes [entry_heap] ([Memory.heap]) which holds the entry heap.
  Takes [env] ([E.env]) which holds the current locals.
  Takes [heap] ([Memory.heap]) which holds the current heap.
  Takes [block] ([nat]) which identifies the owned backing block.
  Takes [offset] ([nat]) which is the slice start offset.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
*)
Local Definition slice_state
  (name : string)
  (entry_env : E.env)
  (entry_heap : Memory.heap)
  (env : E.env)
  (heap : Memory.heap)
  (block offset length capacity : nat) : Prop :=
  H.lookup name env =
    Some (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)) /\
  Z.of_nat length = RSE.length (Sem.local_hseq entry_heap entry_env name) /\
  (length <= capacity)%nat /\
  Z.of_nat capacity < Core.int64_half /\
  SliceOps.elems_in 0 4294967296 (SliceOps.contents heap (Some block)) /\
  (forall position,
     0 <= position < Z.of_nat length ->
     nth (offset + Z.to_nat position) (SliceOps.contents heap (Some block)) 0 =
       RSE.index (Sem.local_hseq entry_heap entry_env name) position).

(**
  [epc_inv] is the loop invariant at the head of the prefix comparison loop.

  Takes [entry_env] ([E.env]) which holds the function-entry locals.
  Takes [entry_heap] ([Memory.heap]) which holds the function-entry heap.
  Takes [env] ([E.env]) which holds the current loop-head locals.
  Takes [heap] ([Memory.heap]) which holds the current heap.
*)
Local Definition epc_inv
  (entry_env : E.env)
  (entry_heap : Memory.heap)
  (env : E.env)
  (heap : Memory.heap) : Prop :=
  exists old_s_blk old_s_off old_s_len old_s_cap
         old_e_blk old_e_off old_e_len old_e_cap
         new_s_blk new_s_off new_s_len new_s_cap
         new_e_blk new_e_off new_e_len new_e_cap
         index,
    slice_state "oldStarts" entry_env entry_heap env heap
      old_s_blk old_s_off old_s_len old_s_cap /\
    slice_state "oldEnds" entry_env entry_heap env heap
      old_e_blk old_e_off old_e_len old_e_cap /\
    slice_state "newStarts" entry_env entry_heap env heap
      new_s_blk new_s_off new_s_len new_s_cap /\
    slice_state "newEnds" entry_env entry_heap env heap
      new_e_blk new_e_off new_e_len new_e_cap /\
    H.lookup "index" env = Some (Memory.Leaf (Core.VInt index)) /\
    H.lookup "#t13" env = Some (Memory.Leaf (Core.VInt (Z.of_nat old_s_len))) /\
    Z.of_nat old_s_len = Z.of_nat old_e_len /\
    Z.of_nat new_s_len = Z.of_nat new_e_len /\
    Z.of_nat old_s_len <= Z.of_nat new_s_len /\
    0 <= index <= Z.of_nat old_s_len /\
    (forall position,
       0 <= position < index ->
       RSE.index (Sem.local_hseq entry_heap entry_env "oldStarts") position =
         RSE.index (Sem.local_hseq entry_heap entry_env "newStarts") position /\
       RSE.index (Sem.local_hseq entry_heap entry_env "oldEnds") position =
         RSE.index (Sem.local_hseq entry_heap entry_env "newEnds") position) /\
    epc_temps env.

(**
  [epc_invs] attaches [epc_inv] to loop 0 of [epochPrefixCompatible].

  Takes [fn_name] ([string]) which identifies the function.
  Takes [entry_env] ([E.env]) which holds the entry locals.
  Takes [entry_heap] ([Memory.heap]) which holds the entry heap.
*)
Local Definition epc_invs
  (fn_name : string)
  (entry_env : E.env)
  (entry_heap : Memory.heap) : Sem.invariants :=
  if String.eqb fn_name "epochPrefixCompatible" then
    [(Sem.loop_of body "epochPrefixCompatible" 0, epc_inv entry_env entry_heap)]
  else
    [].

(**
  [epc_tinvs] existentially packages [epc_inv] for the termination VC.

  Takes [fn_name] ([string]) which identifies the function.
  Takes [entry_env] ([E.env]) which holds the entry locals.
*)
Local Definition epc_tinvs
  (fn_name : string)
  (entry_env : E.env) : GoEffects.invariants :=
  if String.eqb fn_name "epochPrefixCompatible" then
    [(Sem.loop_of body "epochPrefixCompatible" 0,
      fun env heap => exists entry_heap, epc_inv entry_env entry_heap env heap)]
  else
    [].

(**
  [epc_ranks] assigns termination rank 1 to [epochPrefixCompatible].

  Takes [fn_name] ([string]) which identifies the function.
*)
Local Definition epc_ranks (fn_name : string) : GoEffectsTotal.rank :=
  if String.eqb fn_name "epochPrefixCompatible" then
    GoEffectsTotal.Rank 1 (fun _ _ => 0)
  else
    GoEffectsTotal.no_rank.

(**
  [epc_meas] gives the loop variant [len(oldStarts) - index].

  Takes [fn_name] ([string]) which identifies the function.
  Takes [entry_env] ([E.env]) which is unused by the state-local variant.
*)
Local Definition epc_meas
  (fn_name : string)
  (entry_env : E.env) : GoEffectsTotal.measures :=
  if String.eqb fn_name "epochPrefixCompatible" then
    [(Sem.loop_of body "epochPrefixCompatible" 0,
      fun env heap =>
        RSE.length (Sem.local_hseq heap env "oldStarts") -
        Sem.local_int env "index")]
  else
    [].

(**
  [res_bool] extracts a boolean return value from a singleton result list.

  Takes [flag] ([bool]) which is the returned boolean.
*)
Local Lemma res_bool :
  forall flag,
    Sem.result_bool [Memory.Leaf (Core.VBool flag)] = flag.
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
  [hdr_opt_of] recovers a valid slice header tuple from [SliceOps.value_of].

  Takes [block] ([nat]) which identifies the backing block.
  Takes [offset] ([nat]) which is the start index.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
*)
Local Lemma hdr_opt_of :
  forall block offset length capacity,
    (length <= capacity)%nat ->
    Z.of_nat capacity < Core.int64_half ->
    SliceOps.hdr_opt (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)) =
    Some (block, offset, length, capacity).
Proof.
  intros block offset length capacity Hle Hlt.
  unfold SliceOps.hdr_opt, SliceOps.value_of.
  cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
  rewrite String.eqb_refl.
  rewrite (proj2 (Z.leb_le (Z.of_nat length) (Z.of_nat capacity)) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt (Z.of_nat capacity) Core.int64_half) Hlt).
  reflexivity.
Qed.

(**
  [sv64] proves that an in-range 64-bit signed integer satisfies [Memory.scalar_valid
  Core.TInt].

  Takes [value] ([Z]) which lies in [-Core.int64_half <= value < Core.int64_half].
*)
Local Lemma sv64 :
  forall value,
    - Core.int64_half <= value < Core.int64_half ->
    Memory.scalar_valid Core.TInt (Core.VInt value) = true.
Proof.
  unfold Core.int64_half.
  intros value [Hlo Hhi].
  exact (GoEffectsExt.scalar_valid_int64_ext value Hlo Hhi).
Qed.

(**
  [u32_valid] proves that an integer in [[0, 2^32)] satisfies [Words.validb] for
  [Words.Uint32].

  Takes [value] ([Z]) which lies in [0 <= value < 2^32].
*)
Local Lemma u32_valid :
  forall value,
    0 <= value < 4294967296 ->
    Words.validb Words.Uint32 value = true.
Proof.
  intros value Hbound.
  unfold Words.validb, Words.lower_bound, Words.upper_bound, Words.uint32_modulus.
  apply andb_true_iff.
  split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

(**
  [cmp_u32] reduces [Operations.compare] on in-range [uint32] words to the corresponding
  boolean integer comparison.

  Takes [op] ([Operations.cmp_op]) which selects the comparison operator.
  Takes [left] ([Z]) which is the left unsigned operand.
  Takes [right] ([Z]) which is the right unsigned operand.
*)
Local Lemma cmp_u32 :
  forall op left right,
    0 <= left < 4294967296 ->
    0 <= right < 4294967296 ->
    Operations.compare op
      (Words.Word Words.Uint32 left)
      (Words.Word Words.Uint32 right) =
    Some (match op with
          | Operations.Eq => Z.eqb left right
          | Operations.Lt => Z.ltb left right
          | Operations.Le => Z.leb left right
          end).
Proof.
  intros op left right Hleft Hright.
  unfold Operations.compare, Operations.compatible, Words.value_validb.
  cbn.
  rewrite (u32_valid _ Hleft), (u32_valid _ Hright).
  reflexivity.
Qed.

(**
  [contents_append_empty_block] proves that appending an empty slice block to a heap
  leaves [SliceOps.contents] unchanged for every block index.

  Takes [heap] ([Memory.heap]) which is the original heap.
  Takes [block] ([nat]) which is any block index.
*)
Local Lemma contents_append_empty_block :
  forall heap block,
    SliceOps.contents (heap ++ [SliceOps.block []])%list (Some block) =
    SliceOps.contents heap (Some block).
Proof.
  intros heap block.
  unfold SliceOps.contents.
  destruct (Nat.lt_trichotomy block (List.length heap)) as [Hlt | [Heq | Hgt]].
  - rewrite nth_error_app1 by exact Hlt.
    reflexivity.
  - subst block.
    rewrite nth_error_app2 by lia.
    rewrite Nat.sub_diag.
    rewrite (proj2 (nth_error_None heap (List.length heap)) ltac:(lia)).
    reflexivity.
  - rewrite (proj2 (nth_error_None (heap ++ [SliceOps.block []])%list block)
               ltac:(rewrite length_app; cbn; lia)).
    rewrite (proj2 (nth_error_None heap block) ltac:(lia)).
    reflexivity.
Qed.

(**
  [hin_append_empty_block] proves that appending an empty slice block preserves
  [SliceOps.hin] for every slice value.

  Takes [heap] ([Memory.heap]) which is the original heap.
  Takes [slice_val] ([Memory.mem_value]) which is any slice value.
  Takes [lo] ([Z]) which is the lower element bound.
  Takes [hi] ([Z]) which is the upper element bound.
*)
Local Lemma hin_append_empty_block :
  forall heap slice_val lo hi,
    SliceOps.hin heap slice_val lo hi ->
    SliceOps.hin (heap ++ [SliceOps.block []])%list slice_val lo hi.
Proof.
  intros heap slice_val lo hi Hhin.
  unfold SliceOps.hin in *.
  destruct (SliceOps.hdr_opt slice_val) as [[[[blk off] len] cap]|]; [| exact Hhin].
  rewrite contents_append_empty_block.
  exact Hhin.
Qed.

(**
  [hseq_append_empty_block] proves that appending an empty slice block preserves
  [GoSlices.hseq_of] for every slice value.

  Takes [heap] ([Memory.heap]) which is the original heap.
  Takes [slice_val] ([Memory.mem_value]) which is any slice value.
*)
Local Lemma hseq_append_empty_block :
  forall heap slice_val,
    GoSlices.hseq_of (heap ++ [SliceOps.block []])%list (Some slice_val) =
    GoSlices.hseq_of heap (Some slice_val).
Proof.
  intros heap slice_val.
  unfold GoSlices.hseq_of.
  destruct slice_val; try reflexivity.
  unfold SliceOps.hview, SliceOps.hvcap.
  match goal with
  | |- context [SliceOps.hdr_opt ?v] =>
      destruct (SliceOps.hdr_opt v) as [[[[blk off] len] cap]|];
      [rewrite contents_append_empty_block |];
      reflexivity
  end.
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
  [sc_own] resolves the [#slice.own] intrinsic in [epochPrefixCompatible].
*)
Local Lemma sc_own :
  SliceOps.slice_call (GoEffects.program body) "#slice.own" = Some SliceOps.Own.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_len] resolves the [#slice.len] intrinsic in [epochPrefixCompatible].
*)
Local Lemma sc_len :
  SliceOps.slice_call (GoEffects.program body) "#slice.len" = Some SliceOps.Len.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_get] resolves the [#slice.get] intrinsic in [epochPrefixCompatible].
*)
Local Lemma sc_get :
  SliceOps.slice_call (GoEffects.program body) "#slice.get" = Some SliceOps.Get.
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
  [asgn_b1] simplifies [H.assign_local] for a boolean local.

  Takes [name] ([string]) which names the local.
  Takes [flag] ([bool]) which is the new boolean value.
  Takes [env] ([E.env]) which already binds [name] to a boolean.
*)
Local Lemma asgn_b1 :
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
  [asgn_b2] simplifies [StringOps4.assign_local] for a boolean local.

  Takes [name] ([string]) which names the local.
  Takes [flag] ([bool]) which is the new boolean value.
  Takes [env] ([E.env]) which already binds [name] to a boolean.
*)
Local Lemma asgn_b2 :
  forall name flag env,
    (exists prior, H.lookup name env = Some (Memory.Leaf (Core.VBool prior))) ->
    StringOps4.assign_local name (Memory.Leaf (Core.VBool flag)) env =
    Some (H.update name (Memory.Leaf (Core.VBool flag)) env).
Proof.
  intros name flag env Hlookup.
  exact (StringOps4.assign_local_extends _ _ _ _ (asgn_b1 name flag env Hlookup)).
Qed.

(**
  [asgn_u32_1] simplifies [H.assign_local] for a [uint32] local.

  Takes [name] ([string]) which names the local.
  Takes [value] ([Z]) which is the new unsigned 32-bit value.
  Takes [env] ([E.env]) which already binds [name] to a valid [uint32].
*)
Local Lemma asgn_u32_1 :
  forall name value env,
    (exists prior,
       H.lookup name env = Some (Memory.WordValue (Words.Word Words.Uint32 prior)) /\
       Words.validb Words.Uint32 prior = true) ->
    Words.validb Words.Uint32 value = true ->
    H.assign_local name (Memory.WordValue (Words.Word Words.Uint32 value)) env =
    Some (H.update name (Memory.WordValue (Words.Word Words.Uint32 value)) env).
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
  [own_u32] evaluates [#slice.own] on a [uint32] slice and records that the resulting
  heap preserves [SliceOps.contents], [SliceOps.hin], and [GoSlices.hseq_of] for every
  existing slice.

  Takes [gen] ([SliceOps.growth]) which supplies fresh allocation tokens.
  Takes [slice_val] ([Memory.mem_value]) which is the slice argument.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Lemma own_u32 :
  forall gen slice_val heap,
    SliceOps.hin heap slice_val 0 4294967296 ->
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
      (forall any_block,
         SliceOps.contents heap_after (Some any_block) =
           SliceOps.contents heap (Some any_block)) /\
      (forall other_val lo hi,
         SliceOps.hin heap other_val lo hi ->
         SliceOps.hin heap_after other_val lo hi) /\
      (forall other_val,
         GoSlices.hseq_of heap_after (Some other_val) =
           GoSlices.hseq_of heap (Some other_val)) /\
      Z.of_nat length = RSE.length (GoSlices.hseq_of heap (Some slice_val)) /\
      (length <= capacity)%nat /\
      Z.of_nat capacity < Core.int64_half /\
      SliceOps.elems_in 0 4294967296 (SliceOps.contents heap_after (Some block)) /\
      (forall position,
         0 <= position < Z.of_nat length ->
         nth (offset + Z.to_nat position)
           (SliceOps.contents heap_after (Some block)) 0 =
           RSE.index (GoSlices.hseq_of heap (Some slice_val)) position).
Proof.
  intros gen slice_val heap Hhin
         [(block & offset & length & capacity & Hhdr & Hle & Hlt) | [Hhdr Hnil]].
  - exists block, offset, length, capacity, heap.
    rewrite (rh_slice_own_hdr gen slice_val heap block offset length capacity Hhdr).
    rewrite (rh_hseq_length_hdr heap slice_val block offset length capacity Hhdr).
    unfold SliceOps.hin in Hhin.
    rewrite Hhdr in Hhin.
    repeat split; try reflexivity; try assumption.
    + intros other_val lo hi Hother.
      exact Hother.
    + intros position Hpos.
      rewrite
        (rh_hseq_index_hdr heap slice_val block offset length capacity position Hhdr Hpos).
      reflexivity.
  - subst slice_val.
    exists (List.length heap), 0%nat, 0%nat, 0%nat, (heap ++ [SliceOps.block []])%list.
    rewrite rh_slice_own_nil, rh_hseq_length_nil.
    unfold Core.int64_half.
    repeat split; try reflexivity; try lia.
    + intros any_block.
      exact (contents_append_empty_block heap any_block).
    + intros other_val lo hi Hother.
      exact (hin_append_empty_block heap other_val lo hi Hother).
    + intros other_val.
      exact (hseq_append_empty_block heap other_val).
    + rewrite SliceOps.contents_block_at.
      reflexivity.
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
       StringOps4.H.same_shape Control.same_shape
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr
       Core.eval_bin option_map Nat.leb Nat.eqb
       Memory.value_valid Words.value_validb Words.of_Z
       SliceOps.vint H.assign_local
       Numeric.eval Numeric.integer Numeric.converted Numeric.lift_word
       Operations.compare Operations.eval_binary Operations.compatible
       Words.value_kind Words.value_integer Words.kind_eqb Bool.eqb andb orb negb].

(**
  [lcbn] simplifies one step including concrete environment lookups.
*)
Local Ltac lcbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results
       StringOps4.heap_execute StringOps4.write_register
       StringOps4.assign_results StringOps4.assign_local
       StringOps4.H.same_shape Control.same_shape
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr
       Core.eval_bin option_map Nat.leb Nat.eqb
       Memory.value_valid Words.value_validb Words.of_Z
       SliceOps.vint H.assign_local
       Numeric.eval Numeric.integer Numeric.converted Numeric.lift_word
       Operations.compare Operations.eval_binary Operations.compatible
       Words.value_kind Words.value_integer Words.kind_eqb
       andb orb negb H.lookup H.update String.eqb Ascii.eqb Bool.eqb].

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
  | |- GoEffectsExt.wp ?prog ?specs ?panic_prop ?strict ?level ?invs
         ?stmt ?post ?rpost ?env ?heap =>
      let q := fresh "q" in
      let Hq := fresh "Hq" in
      let rr := fresh "rr" in
      let Hrr := fresh "Hrr" in
      refine (hide1
        (fun q => GoEffectsExt.wp prog specs panic_prop strict level invs
          stmt q rpost env heap) post _);
      intros q Hq;
      refine (hide1
        (fun rr => GoEffectsExt.wp prog specs panic_prop strict level invs
          stmt q rr env heap) rpost _);
      intros rr Hrr;
      (lazymatch stmt with
       | E.HSeq (E.HIf ?cond ?tbranch ?ebranch) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1
             (fun r => GoEffectsExt.wp prog specs panic_prop strict level invs
               (E.HSeq (E.HIf cond tbranch ebranch) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1
             (fun bt => GoEffectsExt.wp prog specs panic_prop strict level invs
               (E.HSeq (E.HIf cond bt ebranch) r) q rr env heap) tbranch _);
           intros bt Ht;
           refine (hide1
             (fun be => GoEffectsExt.wp prog specs panic_prop strict level invs
               (E.HSeq (E.HIf cond bt be) r) q rr env heap) ebranch _);
           intros be He;
           cbn [GoEffectsExt.wp];
           tac;
           subst bt be r
       | E.HSeq (E.HFor ?cond ?body_s ?post_s) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bb := fresh "bb" in
           let Hb := fresh "Hb" in
           let bp := fresh "bp" in
           let Hp := fresh "Hp" in
           refine (hide1
             (fun r => GoEffectsExt.wp prog specs panic_prop strict level invs
               (E.HSeq (E.HFor cond body_s post_s) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1
             (fun bb => GoEffectsExt.wp prog specs panic_prop strict level invs
               (E.HSeq (E.HFor cond bb post_s) r) q rr env heap) body_s _);
           intros bb Hb;
           refine (hide1
             (fun bp => GoEffectsExt.wp prog specs panic_prop strict level invs
               (E.HSeq (E.HFor cond bb bp) r) q rr env heap) post_s _);
           intros bp Hp;
           cbn [GoEffectsExt.wp];
           subst bb bp r
       | E.HSeq ?first ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           refine (hide1
             (fun r => GoEffectsExt.wp prog specs panic_prop strict level invs
               (E.HSeq first r) q rr env heap) rest _);
           intros r Hr;
           cbn [GoEffectsExt.wp];
           tac;
           subst r
       | E.HIf ?cond ?tbranch ?ebranch =>
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1
             (fun bt => GoEffectsExt.wp prog specs panic_prop strict level invs
               (E.HIf cond bt ebranch) q rr env heap) tbranch _);
           intros bt Ht;
           refine (hide1
             (fun be => GoEffectsExt.wp prog specs panic_prop strict level invs
               (E.HIf cond bt be) q rr env heap) ebranch _);
           intros be He;
           cbn [GoEffectsExt.wp];
           tac;
           subst bt be
       | _ => cbn [GoEffectsExt.wp]; tac
       end);
      subst q rr;
      cbn [GoEffects.on_normal]
  | |- GoEffectsTotal.twp ?prog ?specs ?ranks ?level ?bound ?invs ?meas
         ?stmt ?post ?rpost ?env ?heap =>
      let q := fresh "q" in
      let Hq := fresh "Hq" in
      let rr := fresh "rr" in
      let Hrr := fresh "Hrr" in
      refine (hide1
        (fun q => GoEffectsTotal.twp prog specs ranks level bound invs meas
          stmt q rpost env heap) post _);
      intros q Hq;
      refine (hide1
        (fun rr => GoEffectsTotal.twp prog specs ranks level bound invs meas
          stmt q rr env heap) rpost _);
      intros rr Hrr;
      (lazymatch stmt with
       | E.HSeq (E.HIf ?cond ?tbranch ?ebranch) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1
             (fun r => GoEffectsTotal.twp prog specs ranks level bound invs meas
               (E.HSeq (E.HIf cond tbranch ebranch) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1
             (fun bt => GoEffectsTotal.twp prog specs ranks level bound invs meas
               (E.HSeq (E.HIf cond bt ebranch) r) q rr env heap) tbranch _);
           intros bt Ht;
           refine (hide1
             (fun be => GoEffectsTotal.twp prog specs ranks level bound invs meas
               (E.HSeq (E.HIf cond bt be) r) q rr env heap) ebranch _);
           intros be He;
           cbn [GoEffectsTotal.twp];
           tac;
           subst bt be r
       | E.HSeq (E.HFor ?cond ?body_s ?post_s) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bb := fresh "bb" in
           let Hb := fresh "Hb" in
           let bp := fresh "bp" in
           let Hp := fresh "Hp" in
           refine (hide1
             (fun r => GoEffectsTotal.twp prog specs ranks level bound invs meas
               (E.HSeq (E.HFor cond body_s post_s) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1
             (fun bb => GoEffectsTotal.twp prog specs ranks level bound invs meas
               (E.HSeq (E.HFor cond bb post_s) r) q rr env heap) body_s _);
           intros bb Hb;
           refine (hide1
             (fun bp => GoEffectsTotal.twp prog specs ranks level bound invs meas
               (E.HSeq (E.HFor cond bb bp) r) q rr env heap) post_s _);
           intros bp Hp;
           cbn [GoEffectsTotal.twp];
           subst bb bp r
       | E.HSeq ?first ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           refine (hide1
             (fun r => GoEffectsTotal.twp prog specs ranks level bound invs meas
               (E.HSeq first r) q rr env heap) rest _);
           intros r Hr;
           cbn [GoEffectsTotal.twp];
           tac;
           subst r
       | E.HIf ?cond ?tbranch ?ebranch =>
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1
             (fun bt => GoEffectsTotal.twp prog specs ranks level bound invs meas
               (E.HIf cond bt ebranch) q rr env heap) tbranch _);
           intros bt Ht;
           refine (hide1
             (fun be => GoEffectsTotal.twp prog specs ranks level bound invs meas
               (E.HIf cond bt be) q rr env heap) ebranch _);
           intros be He;
           cbn [GoEffectsTotal.twp];
           tac;
           subst bt be
       | _ => cbn [GoEffectsTotal.twp]; tac
       end);
      subst q rr;
      cbn [GoEffects.on_normal]
  | |- ?goal => idtac "EPC_STEP_FAIL:" goal; fail 1
  end.

(**
  [step1] advances one statement with [scbn].
*)
Local Ltac step1 := step_with scbn.

(**
  [lstep1] advances one statement with [lcbn].
*)
Local Ltac lstep1 := step_with lcbn.

(**
  [scall] advances one slice intrinsic call with [scbn].
*)
Local Ltac scall lem := step_with ltac:(rewrite lem; scbn).

(**
  [lcall] advances one slice intrinsic call with [lcbn].
*)
Local Ltac lcall lem := step_with ltac:(rewrite lem; lcbn).

(**
  [astep] advances one [HAssign] statement via [prim4_asgn].
*)
Local Ltac astep trhs tlhs :=
  step_with ltac:(idtac);
  eapply prim4_asgn;
  [ cbv [GoEffectsTotal.top_level]; lia
  | cbn [E.eval_expr Core.eval_bin option_map]; lup; trhs
  | tlhs
  | cbn [GoEffects.on_normal] ].

(**
  [own_step] executes one [#slice.own] call on slice parameter [vslice] and updates the
  environment cleanly.
*)
Local Ltac own_step
  vslice Hvm Hhin Hord blk off len cap heap_next
  Hc_pres Hhin_pres Hhseq_pres Hlen Hle Hlt Hins Hidx :=
  let g := fresh "g" in
  let x := fresh "x" in
  let Hvx := fresh "Hvx" in
  let Hvx_eq := fresh "Hvx_eq" in
  let Hsh := fresh "Hsh" in
  lcall sc_own;
  unfold GoEffectsExt.swp5;
  intro g;
  destruct (own_u32 g vslice _ Hhin Hord)
    as (blk & off & len & cap & heap_next & -> &
        Hc_pres & Hhin_pres & Hhseq_pres & Hlen & Hle & Hlt & Hins & Hidx);
  lcbn;
  destruct (EntryHeap.typed_interface_inv vslice Hvm) as [x [Hvx_eq Hvx]];
  assert (Hsh :
    StringOps4.H.same_shape vslice
      (SliceOps.value_of (SliceOps.Hdr (Some blk) off len cap)) = true)
    by (rewrite Hvx_eq;
        unfold StringOps4.H.same_shape;
        cbn in Hvx |- *;
        rewrite Hvx;
        reflexivity);
  rewrite Hsh;
  lcbn.

(**
  [extract_ord] extracts the header-or-nil disjunction for slice [vslice].
*)
Local Ltac extract_ord vslice Hreg Hord :=
  assert (Hord :
    (exists block offset length capacity,
       SliceOps.hdr_opt vslice = Some (block, offset, length, capacity) /\
       (length <= capacity)%nat /\
       Z.of_nat capacity < Core.int64_half) \/
    (SliceOps.hdr_opt vslice = None /\ vslice = Memory.InterfaceValue None));
  [ match goal with
    | Hs : (exists b o l c, SliceOps.hdr_opt vslice = Some (b, o, l, c) /\ _) \/ _ |- _ =>
        destruct Hs as [(b0 & o0 & l0 & c0 & Hhdr & _ & _ & Hle0 & Hlt0) | [Hhdr Hnil]];
        [left; exists b0, o0, l0, c0; auto | right; auto]
    end
  |].

(**
  [step_epc_prefix] unpacks all four [uint32] slice arguments, owns them, discharges the
  length guard, and establishes [epc_inv] at loop entry.
*)
Local Ltac step_epc_prefix Hargs Hprep Hpre entry_heap Hos Hoe Hns Hne Hret_false :=
  let vos := fresh "vos" in
  let voe := fresh "voe" in
  let vns := fresh "vns" in
  let vne := fresh "vne" in
  let Hvm := fresh "Hvm" in
  let Hvm_os := fresh "Hvm_os" in
  let Hvm_oe := fresh "Hvm_oe" in
  let Hvm_ns := fresh "Hvm_ns" in
  let Hvm_ne := fresh "Hvm_ne" in
  let Hlen_old := fresh "Hlen_old" in
  let Hlen_new := fresh "Hlen_new" in
  let Hreg_os := fresh "Hreg_os" in
  let Hhin_os := fresh "Hhin_os" in
  let Hreg_oe := fresh "Hreg_oe" in
  let Hhin_oe := fresh "Hhin_oe" in
  let Hreg_ns := fresh "Hreg_ns" in
  let Hhin_ns := fresh "Hhin_ns" in
  let Hreg_ne := fresh "Hreg_ne" in
  let Hhin_ne := fresh "Hhin_ne" in
  let Hord_os := fresh "Hord_os" in
  let Hord_oe := fresh "Hord_oe" in
  let Hord_ns := fresh "Hord_ns" in
  let Hord_ne := fresh "Hord_ne" in
  let bos := fresh "bos" in
  let oos := fresh "oos" in
  let los := fresh "los" in
  let cos := fresh "cos" in
  let h1 := fresh "h1" in
  let Hc1 := fresh "Hc1" in
  let Hhin1 := fresh "Hhin1" in
  let Hhs1 := fresh "Hhs1" in
  let Hlen_os := fresh "Hlen_os" in
  let Hle_os := fresh "Hle_os" in
  let Hlt_os := fresh "Hlt_os" in
  let Hins_os := fresh "Hins_os" in
  let Hidx_os := fresh "Hidx_os" in
  let boe := fresh "boe" in
  let ooe := fresh "ooe" in
  let loe := fresh "loe" in
  let coe := fresh "coe" in
  let h2 := fresh "h2" in
  let Hc2 := fresh "Hc2" in
  let Hhin2 := fresh "Hhin2" in
  let Hhs2 := fresh "Hhs2" in
  let Hlen_oe := fresh "Hlen_oe" in
  let Hle_oe := fresh "Hle_oe" in
  let Hlt_oe := fresh "Hlt_oe" in
  let Hins_oe := fresh "Hins_oe" in
  let Hidx_oe := fresh "Hidx_oe" in
  let bns := fresh "bns" in
  let ons := fresh "ons" in
  let lns := fresh "lns" in
  let cns := fresh "cns" in
  let h3 := fresh "h3" in
  let Hc3 := fresh "Hc3" in
  let Hhin3 := fresh "Hhin3" in
  let Hhs3 := fresh "Hhs3" in
  let Hlen_ns := fresh "Hlen_ns" in
  let Hle_ns := fresh "Hle_ns" in
  let Hlt_ns := fresh "Hlt_ns" in
  let Hins_ns := fresh "Hins_ns" in
  let Hidx_ns := fresh "Hidx_ns" in
  let bne := fresh "bne" in
  let one := fresh "one" in
  let lne := fresh "lne" in
  let cne := fresh "cne" in
  let h4 := fresh "h4" in
  let Hc4 := fresh "Hc4" in
  let Hhin4 := fresh "Hhin4" in
  let Hhs4 := fresh "Hhs4" in
  let Hlen_ne := fresh "Hlen_ne" in
  let Hle_ne := fresh "Hle_ne" in
  let Hlt_ne := fresh "Hlt_ne" in
  let Hins_ne := fresh "Hins_ne" in
  let Hidx_ne := fresh "Hidx_ne" in
  let Hgt := fresh "Hgt" in
  cbn [GoEffects.arg_values] in Hargs;
  destruct (H.lookup "oldStarts" _) as [vos|] eqn:Hos; cbn in Hargs; [| discriminate];
  destruct (H.lookup "oldEnds" _) as [voe|] eqn:Hoe; cbn in Hargs; [| discriminate];
  destruct (H.lookup "newStarts" _) as [vns|] eqn:Hns; cbn in Hargs; [| discriminate];
  destruct (H.lookup "newEnds" _) as [vne|] eqn:Hne; cbn in Hargs; [| discriminate];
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
  destruct (H.values_match [vos; voe; vns; vne]
              [Memory.Interface; Memory.Interface; Memory.Interface; Memory.Interface])
    eqn:Hvm;
  [| discriminate];
  cbn -[Memory.typed] in Hvm;
  apply andb_true_iff in Hvm as [Hvm_os Hvm];
  apply andb_true_iff in Hvm as [Hvm_oe Hvm];
  apply andb_true_iff in Hvm as [Hvm_ns Hvm];
  apply andb_true_iff in Hvm as [Hvm_ne _];
  inversion Hprep;
  subst;
  clear Hprep;
  destruct Hpre as
    (Hlen_old & Hlen_new &
     Hreg_os & _ & Hhin_os &
     Hreg_oe & _ & Hhin_oe &
     Hreg_ns & _ & Hhin_ns &
     Hreg_ne & _ & Hhin_ne);
  rh_entry_slice;
  extract_ord vos Hreg_os Hord_os;
  extract_ord voe Hreg_oe Hord_oe;
  extract_ord vns Hreg_ns Hord_ns;
  extract_ord vne Hreg_ne Hord_ne;
  own_step vos Hvm_os Hhin_os Hord_os
    bos oos los cos h1 Hc1 Hhin1 Hhs1 Hlen_os Hle_os Hlt_os Hins_os Hidx_os;
  assert (Hhin_oe1 : SliceOps.hin h1 voe 0 4294967296) by (apply Hhin1; exact Hhin_oe);
  own_step voe Hvm_oe Hhin_oe1 Hord_oe
    boe ooe loe coe h2 Hc2 Hhin2 Hhs2 Hlen_oe Hle_oe Hlt_oe Hins_oe Hidx_oe;
  assert (Hhin_ns2 : SliceOps.hin h2 vns 0 4294967296) by (apply Hhin2, Hhin1; exact Hhin_ns);
  own_step vns Hvm_ns Hhin_ns2 Hord_ns
    bns ons lns cns h3 Hc3 Hhin3 Hhs3 Hlen_ns Hle_ns Hlt_ns Hins_ns Hidx_ns;
  assert (Hhin_ne3 : SliceOps.hin h3 vne 0 4294967296)
    by (apply Hhin3, Hhin2, Hhin1; exact Hhin_ne);
  own_step vne Hvm_ne Hhin_ne3 Hord_ne
    bne one lne cne h4 Hc4 Hhin4 Hhs4 Hlen_ne Hle_ne Hlt_ne Hins_ne Hidx_ne;
  lcall sc_len;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  cbn [SliceOps.len];
  unfold SliceOps.vint;
  lcbn;
  lcall sc_len;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  cbn [SliceOps.len];
  unfold SliceOps.vint;
  lcbn;
  lstep1;
  destruct (Z.of_nat lns <? Z.of_nat los) eqn:Hgt;
  [ apply Z.ltb_lt in Hgt; lstep1; Hret_false | apply Z.ltb_ge in Hgt ];
  lstep1;
  lcall sc_len;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  cbn [SliceOps.len];
  unfold SliceOps.vint;
  lcbn;
  repeat match goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HFor _ _ _) _) _ _ _ _ => fail 1
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HFor _ _ _) _) _ _ _ _ => fail 1
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HFor _ _ _) _ _ _ _ => fail 1
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HFor _ _ _) _ _ _ _ => fail 1
  | |- GoEffectsExt.wp _ _ _ _ _ _ _ _ _ _ _ => lstep1
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ _ _ _ _ _ => lstep1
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
    | H : Z.of_nat los = RSE.length (GoSlices.hseq_of ?hh _) |- exists (_ : Memory.heap), _ =>
        exists hh
    end;
    exists bos, oos, los, cos, boe, ooe, loe, coe, bns, ons, lns, cns, bne, one, lne, cne, 0;
    unfold slice_state, Sem.local_hseq, Sem.hseq in *;
    cbn [H.lookup String.eqb Ascii.eqb Bool.eqb] in *;
    rewrite ?Hos, ?Hoe, ?Hns, ?Hne in *;
    repeat match goal with
    | |- _ /\ _ => split
    end;
    [ reflexivity
    | exact Hlen_os
    | exact Hle_os
    | exact Hlt_os
    | rewrite Hc4, Hc3, Hc2; exact Hins_os
    | intros pos Hpos; rewrite Hc4, Hc3, Hc2; exact (Hidx_os pos Hpos)
    | reflexivity
    | rewrite Hhs1 in Hlen_oe; exact Hlen_oe
    | exact Hle_oe
    | exact Hlt_oe
    | rewrite Hc4, Hc3; exact Hins_oe
    | intros pos Hpos; rewrite Hc4, Hc3, <- Hhs1; exact (Hidx_oe pos Hpos)
    | reflexivity
    | rewrite Hhs2, Hhs1 in Hlen_ns; exact Hlen_ns
    | exact Hle_ns
    | exact Hlt_ns
    | rewrite Hc4; exact Hins_ns
    | intros pos Hpos; rewrite Hc4, <- Hhs1, <- Hhs2; exact (Hidx_ns pos Hpos)
    | reflexivity
    | rewrite Hhs3, Hhs2, Hhs1 in Hlen_ne; exact Hlen_ne
    | exact Hle_ne
    | exact Hlt_ne
    | exact Hins_ne
    | intros pos Hpos; rewrite <- Hhs1, <- Hhs2, <- Hhs3; exact (Hidx_ne pos Hpos)
    | reflexivity
    | reflexivity
    | rewrite Hhs1 in Hlen_oe; lia
    | rewrite Hhs2, Hhs1 in Hlen_ns; rewrite Hhs3, Hhs2, Hhs1 in Hlen_ne; lia
    | lia
    | lia
    | lia
    | intros pos Hpos; lia
    | unfold epc_temps;
      repeat match goal with
      | |- _ /\ _ => split
      end;
      eexists; first [ reflexivity | split; reflexivity ] ]
  |].

(**
  [step_epc_iter] symbolically executes one iteration of the prefix comparison loop,
  routing early mismatch returns to [Hret_false] and loop exit to [Hbreak].
*)
Local Ltac step_epc_iter
  bos oos los boe ooe loe bns ons lns bne one lne index loop_heap
  Hlu_os Hlu_oe Hlu_ns Hlu_ne Hindex Ht13_eq
  Hins_os Hins_oe Hins_ns Hins_ne
  Hlen_eq_old Hlen_eq_new Hlen_le Htemps
  vos_val vns_val voe_val vne_val
  Hret_false Hbreak :=
  let Ht2 := fresh "Ht2" in
  let Ht3 := fresh "Ht3" in
  let Ht4 := fresh "Ht4" in
  let Ht5 := fresh "Ht5" in
  let Ht6 := fresh "Ht6" in
  let Ht12 := fresh "Ht12" in
  let Ht7 := fresh "Ht7" in
  let Ht8 := fresh "Ht8" in
  let Ht9 := fresh "Ht9" in
  let Ht10 := fresh "Ht10" in
  let Ht11 := fresh "Ht11" in
  let Hcmp := fresh "Hcmp" in
  let Hvos := fresh "Hvos" in
  let Hvns := fresh "Hvns" in
  let Hvoe := fresh "Hvoe" in
  let Hvne := fresh "Hvne" in
  let Heq_s := fresh "Heq_s" in
  let Heq_e := fresh "Heq_e" in
  cbn [E.eval_expr];
  destruct Htemps as (Ht2 & Ht3 & Ht4 & Ht5 & Ht6 & Ht12 & Ht7 & Ht8 & Ht9 & Ht10 & Ht11);
  step1;
  lup;
  rewrite Hindex, Ht13_eq;
  scbn;
  destruct (index <? Z.of_nat los) eqn:Hcmp;
  [ apply Z.ltb_lt in Hcmp | apply Z.ltb_ge in Hcmp; step1; Hbreak ];
  scall sc_get;
  lup;
  rewrite Hlu_os, Hindex;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 index) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt index (Z.of_nat los)) ltac:(lia));
  unfold SliceOps.vint;
  scbn;
  set (vos_val := nth (oos + Z.to_nat index) (SliceOps.contents loop_heap (Some bos)) 0);
  assert (Hvos : 0 <= vos_val < 4294967296)
    by apply (SliceOps.elems_in_nth 0 4294967296 _ _ ltac:(lia) Hins_os);
  rewrite (asgn_i "#t2" vos_val) by (lup; exact Ht2);
  scbn;
  step1;
  lup;
  scbn;
  rewrite (sv64 vos_val ltac:(unfold Core.int64_half; lia));
  unfold Words.of_Z;
  rewrite (rh_normalize_uint32_id vos_val Hvos);
  rewrite (asgn_u32_1 "#t3" vos_val)
    by first [ lup; exact Ht3 | apply u32_valid; exact Hvos ];
  scbn;
  scall sc_get;
  lup;
  rewrite Hlu_ns, Hindex;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 index) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt index (Z.of_nat lns)) ltac:(lia));
  unfold SliceOps.vint;
  scbn;
  set (vns_val := nth (ons + Z.to_nat index) (SliceOps.contents loop_heap (Some bns)) 0);
  assert (Hvns : 0 <= vns_val < 4294967296)
    by apply (SliceOps.elems_in_nth 0 4294967296 _ _ ltac:(lia) Hins_ns);
  rewrite (asgn_i "#t4" vns_val) by (lup; exact Ht4);
  scbn;
  step1;
  lup;
  scbn;
  rewrite (sv64 vns_val ltac:(unfold Core.int64_half; lia));
  unfold Words.of_Z;
  rewrite (rh_normalize_uint32_id vns_val Hvns);
  rewrite (asgn_u32_1 "#t5" vns_val)
    by first [ lup; exact Ht5 | apply u32_valid; exact Hvns ];
  scbn;
  step1;
  lup;
  scbn;
  rewrite (cmp_u32 Operations.Eq vos_val vns_val Hvos Hvns);
  scbn;
  rewrite (asgn_b1 "#t6" (vos_val =? vns_val)) by (lup; exact Ht6);
  scbn;
  astep
    ltac:(reflexivity)
    ltac:(apply asgn_b2; lup; exact Ht12);
  step1;
  lup;
  scbn;
  destruct (vos_val =? vns_val) eqn:Heq_s;
  cbn [Bool.eqb];
  [ apply Z.eqb_eq in Heq_s
  | step1;
    step1;
    lup;
    scbn;
    step1;
    Hret_false ];
  scall sc_get;
  lup;
  rewrite Hlu_oe, Hindex;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 index) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt index (Z.of_nat loe)) ltac:(lia));
  unfold SliceOps.vint;
  scbn;
  set (voe_val := nth (ooe + Z.to_nat index) (SliceOps.contents loop_heap (Some boe)) 0);
  assert (Hvoe : 0 <= voe_val < 4294967296)
    by apply (SliceOps.elems_in_nth 0 4294967296 _ _ ltac:(lia) Hins_oe);
  rewrite (asgn_i "#t7" voe_val) by (lup; exact Ht7);
  scbn;
  step1;
  lup;
  scbn;
  rewrite (sv64 voe_val ltac:(unfold Core.int64_half; lia));
  unfold Words.of_Z;
  rewrite (rh_normalize_uint32_id voe_val Hvoe);
  rewrite (asgn_u32_1 "#t8" voe_val)
    by first [ lup; exact Ht8 | apply u32_valid; exact Hvoe ];
  scbn;
  scall sc_get;
  lup;
  rewrite Hlu_ne, Hindex;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 index) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt index (Z.of_nat lne)) ltac:(lia));
  unfold SliceOps.vint;
  scbn;
  set (vne_val := nth (one + Z.to_nat index) (SliceOps.contents loop_heap (Some bne)) 0);
  assert (Hvne : 0 <= vne_val < 4294967296)
    by apply (SliceOps.elems_in_nth 0 4294967296 _ _ ltac:(lia) Hins_ne);
  rewrite (asgn_i "#t9" vne_val) by (lup; exact Ht9);
  scbn;
  step1;
  lup;
  scbn;
  rewrite (sv64 vne_val ltac:(unfold Core.int64_half; lia));
  unfold Words.of_Z;
  rewrite (rh_normalize_uint32_id vne_val Hvne);
  rewrite (asgn_u32_1 "#t10" vne_val)
    by first [ lup; exact Ht10 | apply u32_valid; exact Hvne ];
  scbn;
  step1;
  lup;
  scbn;
  rewrite (cmp_u32 Operations.Eq voe_val vne_val Hvoe Hvne);
  scbn;
  rewrite (asgn_b1 "#t11" (voe_val =? vne_val)) by (lup; exact Ht11);
  scbn;
  astep
    ltac:(reflexivity)
    ltac:(apply asgn_b2;
          lup;
          eexists;
          reflexivity);
  step1;
  lup;
  scbn;
  destruct (voe_val =? vne_val) eqn:Heq_e;
  cbn [Bool.eqb];
  [ apply Z.eqb_eq in Heq_e
  | step1;
    Hret_false ];
  step1;
  astep
    ltac:(rewrite Hindex;
          cbn [Core.eval_bin option_map];
          rewrite (Core.normalize64_identity (index + 1))
            by (unfold Core.signed64, Core.int64_half in *; lia);
          reflexivity)
    ltac:(apply asgn_i; lup; exists index; exact Hindex).

(**
  [epc_vc] proves the partial-correctness and panic-freedom VC for
  [epochPrefixCompatible].

  Takes [panic_prop] ([Prop]) which is [True] for functional proofs and [False] for
  panic-freedom.
  Takes [target_post] ([Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop])
  which is implied by [epc_post].
*)
Local Lemma epc_vc :
  forall (panic_prop : Prop)
         (target_post : Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop),
    (forall args entry_heap result final_heap,
       epc_post args entry_heap result final_heap ->
       target_post args entry_heap result final_heap) ->
    GoEffectsExt.program_vc_h
      (GoEffects.program body)
      (EntryHeap.with_entry body epc_pre target_post rh_specs)
      panic_prop true 5 epc_invs (E.functions (GoEffects.program body)).
Proof.
  intros panic_prop target_post Himp.
  cbn [GoEffectsExt.program_vc_h GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsExt.fn_vc_h, epc_invs.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb].
  split; [reflexivity |].
  intros args vals entry_env Hargs Hprep entry_heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let Hos := fresh "Hos" in
  let Hoe := fresh "Hoe" in
  let Hns := fresh "Hns" in
  let Hne := fresh "Hne" in
  step_epc_prefix Hargs Hprep Hpre entry_heap Hos Hoe Hns Hne
    ltac:(cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split; [reflexivity |];
          apply Himp;
          unfold epc_post, Sem.hseq;
          rewrite res_bool, Hos, Hns;
          split; [intros _ Hcontra; discriminate |];
          split; [intros Hzero; lia |];
          intros Hcontra;
          discriminate).
  intros loop_env loop_heap
         (bos1 & oos1 & los1 & cos1 &
          boe1 & ooe1 & loe1 & coe1 &
          bns1 & ons1 & lns1 & cns1 &
          bne1 & one1 & lne1 & cne1 &
          index &
          [Hlu_os1 [Hlen_os1 [Hle_os1 [Hlt_os1 [Hins_os1 Hidx_os1]]]]] &
          [Hlu_oe1 [Hlen_oe1 [Hle_oe1 [Hlt_oe1 [Hins_oe1 Hidx_oe1]]]]] &
          [Hlu_ns1 [Hlen_ns1 [Hle_ns1 [Hlt_ns1 [Hins_ns1 Hidx_ns1]]]]] &
          [Hlu_ne1 [Hlen_ne1 [Hle_ne1 [Hlt_ne1 [Hins_ne1 Hidx_ne1]]]]] &
          Hindex & Ht13_eq & Hlen_eq_old & Hlen_eq_new & Hlen_le & Hrng & Hpref & Htemps) _.
  let vos_val := fresh "vos_val" in
  let vns_val := fresh "vns_val" in
  let voe_val := fresh "voe_val" in
  let vne_val := fresh "vne_val" in
  step_epc_iter
    bos1 oos1 los1 boe1 ooe1 loe1 bns1 ons1 lns1 bne1 one1 lne1 index loop_heap
    Hlu_os1 Hlu_oe1 Hlu_ns1 Hlu_ne1 Hindex Ht13_eq
    Hins_os1 Hins_oe1 Hins_ns1 Hins_ne1
    Hlen_eq_old Hlen_eq_new Hlen_le Htemps
    vos_val vns_val voe_val vne_val
    ltac:(cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split; [reflexivity |];
          apply Himp;
          unfold epc_post, Sem.hseq;
          rewrite res_bool, Hos;
          unfold Sem.local_hseq, Sem.hseq in Hlen_os1;
          cbn [H.lookup String.eqb Ascii.eqb Bool.eqb] in Hlen_os1;
          split; [intros _ Hcontra; discriminate |];
          split; [intros Hzero; lia |];
          intros Hcontra;
          discriminate)
    ltac:(cbn [GoEffects.on_break];
          step1;
          cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split; [reflexivity |];
          apply Himp;
          unfold epc_post, Sem.hseq;
          rewrite res_bool, Hos, Hoe, Hns, Hne;
          unfold Sem.local_hseq, Sem.hseq in Hlen_os1, Hlen_ns1, Hpref;
          cbn [H.lookup String.eqb Ascii.eqb Bool.eqb] in Hlen_os1, Hlen_ns1, Hpref;
          split; [intros; lia |];
          split; [intros; reflexivity |];
          intros _;
          split; [lia |];
          intros position Hpos;
          apply Hpref;
          lia).
  exists bos1, oos1, los1, cos1, boe1, ooe1, loe1, coe1,
         bns1, ons1, lns1, cns1, bne1, one1, lne1, cne1, (index + 1).
  unfold slice_state.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - lup; exact Hlu_os1.
  - exact Hlen_os1.
  - exact Hle_os1.
  - exact Hlt_os1.
  - exact Hins_os1.
  - exact Hidx_os1.
  - lup; exact Hlu_oe1.
  - exact Hlen_oe1.
  - exact Hle_oe1.
  - exact Hlt_oe1.
  - exact Hins_oe1.
  - exact Hidx_oe1.
  - lup; exact Hlu_ns1.
  - exact Hlen_ns1.
  - exact Hle_ns1.
  - exact Hlt_ns1.
  - exact Hins_ns1.
  - exact Hidx_ns1.
  - lup; exact Hlu_ne1.
  - exact Hlen_ne1.
  - exact Hle_ne1.
  - exact Hlt_ne1.
  - exact Hins_ne1.
  - exact Hidx_ne1.
  - lup; reflexivity.
  - lup; exact Ht13_eq.
  - exact Hlen_eq_old.
  - exact Hlen_eq_new.
  - exact Hlen_le.
  - lia.
  - lia.
  - intros position Hpos.
    destruct (Z.eq_dec position index) as [-> | Hneq].
    + rewrite <- (Hidx_os1 index ltac:(lia)).
      rewrite <- (Hidx_ns1 index ltac:(lia)).
      rewrite <- (Hidx_oe1 index ltac:(lia)).
      rewrite <- (Hidx_ne1 index ltac:(lia)).
      fold vos_val vns_val voe_val vne_val.
      split; assumption.
    + apply Hpref.
      lia.
  - unfold epc_temps.
    repeat match goal with
    | |- _ /\ _ => split
    end;
    lup;
    eexists;
    first [ reflexivity | split; [reflexivity | apply u32_valid; lia] ].
Qed.

(**
  [epc_term] certifies termination of [epochPrefixCompatible] via the variant
  [len(oldStarts) - index].
*)
Local Lemma epc_term : goal_4.
Proof.
  unfold goal_4.
  apply (GoEffectsTotal.terminates_from_heap_of_tvc
           body _ rh_specs epc_tinvs epc_meas epc_ranks).
  cbn [GoEffectsTotal.tprogram_vc GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsTotal.tfn_vc, epc_tinvs, epc_meas, epc_ranks.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb
       GoEffectsTotal.rank_level GoEffectsTotal.rank_measure].
  split; [reflexivity |].
  intros args vals entry_env Hargs Hprep entry_heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let Hos := fresh "Hos" in
  let Hoe := fresh "Hoe" in
  let Hns := fresh "Hns" in
  let Hne := fresh "Hne" in
  step_epc_prefix Hargs Hprep Hpre entry_heap Hos Hoe Hns Hne ltac:(exact I).
  intros loop_env loop_heap
         (entry_heap0 &
          bos1 & oos1 & los1 & cos1 &
          boe1 & ooe1 & loe1 & coe1 &
          bns1 & ons1 & lns1 & cns1 &
          bne1 & one1 & lne1 & cne1 &
          index &
          [Hlu_os1 [Hlen_os1 [Hle_os1 [Hlt_os1 [Hins_os1 Hidx_os1]]]]] &
          [Hlu_oe1 [Hlen_oe1 [Hle_oe1 [Hlt_oe1 [Hins_oe1 Hidx_oe1]]]]] &
          [Hlu_ns1 [Hlen_ns1 [Hle_ns1 [Hlt_ns1 [Hins_ns1 Hidx_ns1]]]]] &
          [Hlu_ne1 [Hlen_ne1 [Hle_ne1 [Hlt_ne1 [Hins_ne1 Hidx_ne1]]]]] &
          Hindex & Ht13_eq & Hlen_eq_old & Hlen_eq_new & Hlen_le & Hrng & Hpref & Htemps) _.
  split.
  - unfold Sem.local_hseq, Sem.hseq.
    rewrite Hlu_os1.
    rewrite (rh_hseq_length_hdr _ _ bos1 oos1 los1 cos1
               (hdr_opt_of bos1 oos1 los1 cos1 Hle_os1 Hlt_os1)).
    rewrite (lint_v _ _ _ Hindex).
    lia.
  - let vos_val := fresh "vos_val" in
    let vns_val := fresh "vns_val" in
    let voe_val := fresh "voe_val" in
    let vne_val := fresh "vne_val" in
    step_epc_iter
      bos1 oos1 los1 boe1 ooe1 loe1 bns1 ons1 lns1 bne1 one1 lne1 index loop_heap
      Hlu_os1 Hlu_oe1 Hlu_ns1 Hlu_ne1 Hindex Ht13_eq
      Hins_os1 Hins_oe1 Hins_ns1 Hins_ne1
      Hlen_eq_old Hlen_eq_new Hlen_le Htemps
      vos_val vns_val voe_val vne_val
      ltac:(exact I)
      ltac:(cbn [GoEffects.on_break]; step1; exact I);
    split.
    + exists entry_heap0, bos1, oos1, los1, cos1, boe1, ooe1, loe1, coe1,
             bns1, ons1, lns1, cns1, bne1, one1, lne1, cne1, (index + 1).
      unfold slice_state.
      repeat match goal with
      | |- _ /\ _ => split
      end.
      * lup; exact Hlu_os1.
      * exact Hlen_os1.
      * exact Hle_os1.
      * exact Hlt_os1.
      * exact Hins_os1.
      * exact Hidx_os1.
      * lup; exact Hlu_oe1.
      * exact Hlen_oe1.
      * exact Hle_oe1.
      * exact Hlt_oe1.
      * exact Hins_oe1.
      * exact Hidx_oe1.
      * lup; exact Hlu_ns1.
      * exact Hlen_ns1.
      * exact Hle_ns1.
      * exact Hlt_ns1.
      * exact Hins_ns1.
      * exact Hidx_ns1.
      * lup; exact Hlu_ne1.
      * exact Hlen_ne1.
      * exact Hle_ne1.
      * exact Hlt_ne1.
      * exact Hins_ne1.
      * exact Hidx_ne1.
      * lup; reflexivity.
      * lup; exact Ht13_eq.
      * exact Hlen_eq_old.
      * exact Hlen_eq_new.
      * exact Hlen_le.
      * lia.
      * lia.
      * intros position Hpos.
        destruct (Z.eq_dec position index) as [-> | Hneq].
        -- rewrite <- (Hidx_os1 index ltac:(lia)).
           rewrite <- (Hidx_ns1 index ltac:(lia)).
           rewrite <- (Hidx_oe1 index ltac:(lia)).
           rewrite <- (Hidx_ne1 index ltac:(lia)).
           fold vos_val vns_val voe_val vne_val.
           split; assumption.
        -- apply Hpref.
           lia.
      * unfold epc_temps.
        repeat match goal with
        | |- _ /\ _ => split
        end;
        lup;
        eexists;
        first [ reflexivity | split; [reflexivity | apply u32_valid; lia] ].
    + unfold Sem.local_hseq, Sem.hseq.
      rewrite (lint_v _ "index" (index + 1)) by (lup; reflexivity).
      rewrite (lint_v _ "index" index Hindex).
      lup.
      rewrite Hlu_os1.
      rewrite (rh_hseq_length_hdr _ _ bos1 oos1 los1 cos1
                 (hdr_opt_of bos1 oos1 los1 cos1 Hle_os1 Hlt_os1)).
      lia.
Qed.

(**
  [epc_both] bundles all three functional postconditions and progress via
  [EntryHeap.contract_nostuck].
*)
Local Lemma epc_both : (goal_0 /\ goal_1 /\ goal_2) /\ nostuck_goal.
Proof.
  destruct (EntryHeap.contract_nostuck
              body epc_pre epc_post rh_specs epc_invs body_wf
              (epc_vc True epc_post (fun _ _ _ _ H => H))) as [Hholds Hnostuck].
  split.
  - split.
    + intros args entry_heap result final_heap Hpre Hret.
      exact (proj1
        (Hholds args entry_heap result final_heap ltac:(unfold epc_pre; tauto) Hret)).
    + split.
      * intros args entry_heap result final_heap Hpre Hret.
        exact (proj1 (proj2
          (Hholds args entry_heap result final_heap ltac:(unfold epc_pre; tauto) Hret))).
      * intros args entry_heap result final_heap Hpre Hret.
        exact (proj2 (proj2
          (Hholds args entry_heap result final_heap ltac:(unfold epc_pre; tauto) Hret))).
  - intros gen args vals initial Hpre.
    exact (Hnostuck gen args vals initial ltac:(unfold epc_pre; tauto)).
Qed.

(**
  [epochPrefixCompatible_contract] certifies the length rejection, empty-prefix
  acceptance, prefix equality postcondition, panic-freedom, and termination of
  [epochPrefixCompatible].
*)
Theorem epochPrefixCompatible_contract : subject_goal.
Proof.
  destruct epc_both as [(Hgoal0 & Hgoal1 & Hgoal2) _].
  unfold subject_goal.
  split; [exact Hgoal0 |].
  split; [exact Hgoal1 |].
  split; [exact Hgoal2 |].
  split.
  - intros gen args vals initial Hpre.
    exact (EntryHeap.nopanic_of_vc
             body epc_pre rh_specs epc_invs true
             (epc_vc False _ (fun _ _ _ _ _ => I))
             gen args vals initial ltac:(unfold epc_pre; tauto)).
  - exact epc_term.
Qed.

(**
  [epochPrefixCompatible_contract_nostuck] certifies progress for
  [epochPrefixCompatible].
*)
Theorem epochPrefixCompatible_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 epc_both).
Qed.
