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
From RocqHopper.Spec Require Import Triple.
From RocqHopper.RH Require Import ApiV2Slices.
From RH.Subjects.proofs.isShuffleEligible Require Import isShuffleEligible_contract_subject.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [x3_all_of_vc] derives functional correctness, panic-freedom, and progress in a single
  [GoEffectsExt] verification-condition pass at level 3.

  Takes [function_body] ([GoEffects.func]) which is the lowered Go function.
  Takes [precondition] ([GoEffects.args -> Prop]) which constrains entry inputs.
  Takes [postcondition] ([GoEffects.args -> GoEffects.result -> Prop]) which constrains
  normal return values.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [invariants] ([string -> E.env -> GoEffects.invariants]) which supplies loop
  invariants.
*)
Local Lemma x3_all_of_vc :
  forall function_body precondition postcondition specifications invariants,
  GoEffects.check_function function_body = true ->
  GoEffectsExt.program_vc (GoEffects.program function_body)
    (GoEffects.with_entry function_body precondition postcondition specifications)
    False true 3 invariants (E.functions (GoEffects.program function_body)) ->
  Triple.holds GoEffectsExt.returns_x3 function_body precondition postcondition /\
  GoEffectsExt.never_panics_x3 function_body precondition /\
  GoEffectsExt.never_stuck_x3 function_body precondition.
Proof.
  intros function_body precondition postcondition specifications invariants
    Hcheck Hvc.
  split; [| split].
  - intros args result Hpre Hret.
    destruct (GoEffectsExt.returns_extend5 function_body args result
      (GoEffectsExt.returns_extend4 function_body args result Hret))
      as (growth & values & steps & final_env & final_heap & Hargs & Hsteps).
    set (entry_specs :=
      GoEffects.with_entry function_body precondition postcondition specifications)
      in *.
    assert (Hspec :
      entry_specs (GoEffects.entry function_body) =
        GoEffects.Spec precondition postcondition).
    { unfold entry_specs, GoEffects.with_entry. now rewrite String.eqb_refl. }
    destruct (E.prepare_function (GoEffects.program function_body)
      (GoEffects.entry function_body) [] values) as [frame | err] eqn:Hprep.
    + apply (GoEffectsExt.safe_steps (GoEffects.program function_body) entry_specs
        False true 3 (GoEffects.lift_invs invariants)
        (fun returned _ => postcondition args returned) growth
        (GoEffectsExt.mode_strict 3)
        (GoEffectsExt.program_vc_lift _ _ _ _ _ _ _ Hvc) steps _ _ Hsteps).
      apply (GoEffectsExt.start_safe function_body entry_specs False true 3
        invariants _ args values);
        [exact Hvc | exact Hargs | intros _; exists frame; exact Hprep |
         rewrite Hspec; exact Hpre | rewrite Hspec; cbn; auto].
    + unfold E.start, E.start_with_heap in Hsteps.
      rewrite Hprep in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - intros args Hpre Hpanic.
    destruct (GoEffectsExt.panics_extend5 function_body args
      (GoEffectsExt.panics_extend4 function_body args Hpanic))
      as (growth & values & steps & payload & final_heap & Hargs & Hsteps).
    set (entry_specs :=
      GoEffects.with_entry function_body precondition postcondition specifications)
      in *.
    assert (Hspec :
      entry_specs (GoEffects.entry function_body) =
        GoEffects.Spec precondition postcondition).
    { unfold entry_specs, GoEffects.with_entry. now rewrite String.eqb_refl. }
    destruct (E.prepare_function (GoEffects.program function_body)
      (GoEffects.entry function_body) [] values) as [frame | err] eqn:Hprep.
    + apply (GoEffectsExt.safe_steps (GoEffects.program function_body) entry_specs
        False true 3 (GoEffects.lift_invs invariants) (fun _ _ => True) growth
        (GoEffectsExt.mode_strict 3)
        (GoEffectsExt.program_vc_lift _ _ _ _ _ _ _ Hvc) steps _ _ Hsteps).
      apply (GoEffectsExt.start_safe function_body entry_specs False true 3
        invariants _ args values);
        [exact Hvc | exact Hargs | intros _; exists frame; exact Hprep |
         rewrite Hspec; exact Hpre | cbn; auto].
    + unfold E.start, E.start_with_heap in Hsteps.
      rewrite Hprep in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - exact (GoEffectsExt.nostuck_of_vc_x3 function_body precondition postcondition
      False specifications invariants Hcheck Hvc).
Qed.

(**
  [values_match_cons_inv] peels one element typing proof off [H.values_match].

  Takes [value] ([Memory.value]) which is the head runtime value.
  Takes [rest] ([list Memory.value]) which holds the remaining runtime values.
  Takes [expected_type] ([Memory.type_]) which is the head parameter type.
  Takes [remaining_types] ([list Memory.type_]) which holds the remaining types.
*)
Local Lemma values_match_cons_inv :
  forall value rest expected_type remaining_types,
  H.values_match (value :: rest) (expected_type :: remaining_types) = true ->
  Memory.typed expected_type value = true /\
  H.values_match rest remaining_types = true.
Proof.
  intros value rest expected_type remaining_types Hmatch.
  simpl in Hmatch.
  apply Bool.andb_true_iff.
  exact Hmatch.
Qed.

(**
  [typed_int_inv] unpacks a well-typed [Core.TInt] memory value into its signed 64-bit
  integer payload and bounds.

  Takes [value] ([Memory.value]) which is checked against [Core.TInt].
*)
Local Lemma typed_int_inv : forall value,
  Memory.typed (Memory.Scalar Core.TInt) value = true ->
  exists integer,
    value = Memory.Leaf (Core.VInt integer) /\
    (- Core.int64_half <= integer < Core.int64_half).
Proof.
  intros value Htyped.
  destruct value; cbn [Memory.typed] in Htyped; try discriminate.
  match type of Htyped with
  | Memory.scalar_valid _ ?scalar = true =>
      destruct scalar; cbn in Htyped; try discriminate;
      apply Bool.andb_true_iff in Htyped as [Hlow Hhigh];
      apply Z.leb_le in Hlow;
      apply Z.ltb_lt in Hhigh;
      eexists; split; [reflexivity | exact (conj Hlow Hhigh)]
  end.
Qed.

(**
  [typed_u32_inv] unpacks a well-typed [Words.Uint32] memory value into its unsigned
  32-bit integer payload and bounds.

  Takes [value] ([Memory.value]) which is checked against [Words.Uint32].
*)
Local Lemma typed_u32_inv : forall value,
  Memory.typed (Memory.Word Words.Uint32) value = true ->
  exists word,
    value = Memory.WordValue (Words.Word Words.Uint32 word) /\
    0 <= word < 4294967296.
Proof.
  intros value Htyped.
  destruct value; cbn [Memory.typed] in Htyped; try discriminate.
  match type of Htyped with
  | Words.typed _ ?word = true =>
      destruct word as [kind integer];
      unfold Words.typed, Words.kind_eqb in Htyped;
      destruct kind; cbn in Htyped; try discriminate;
      apply Words.value_validb_true_iff in Htyped;
      unfold Words.in_range, Words.lower_bound, Words.upper_bound,
        Words.uint32_modulus in Htyped;
      cbn in Htyped;
      exists integer; split; [reflexivity | lia]
  end.
Qed.

(**
  [typed_u64_inv] unpacks a well-typed [Words.Uint64] memory value into its unsigned
  64-bit integer payload and bounds.

  Takes [value] ([Memory.value]) which is checked against [Words.Uint64].
*)
Local Lemma typed_u64_inv : forall value,
  Memory.typed (Memory.Word Words.Uint64) value = true ->
  exists word,
    value = Memory.WordValue (Words.Word Words.Uint64 word) /\
    0 <= word < 18446744073709551616.
Proof.
  intros value Htyped.
  destruct value; cbn [Memory.typed] in Htyped; try discriminate.
  match type of Htyped with
  | Words.typed _ ?word = true =>
      destruct word as [kind integer];
      unfold Words.typed, Words.kind_eqb in Htyped;
      destruct kind; cbn in Htyped; try discriminate;
      apply Words.value_validb_true_iff in Htyped;
      unfold Words.in_range, Words.lower_bound, Words.upper_bound,
        Words.uint64_modulus in Htyped;
      cbn in Htyped;
      exists integer; split; [reflexivity | lia]
  end.
Qed.

(**
  [wp_hseq] steps a sequential composition without unfolding its continuation.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [first_stmt] ([E.statement]) which executes first.
  Takes [second_stmt] ([E.statement]) which executes afterwards.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables.
  Takes [current_heap] ([Memory.heap]) which holds the heap state.
*)
Local Lemma wp_hseq :
  forall program specifications panic_post strict_mode level invariants
    first_stmt second_stmt posts ret_post current_env current_heap,
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    first_stmt
    (GoEffects.Posts
      (GoEffectsExt.wp program specifications panic_post strict_mode level
        invariants second_stmt posts ret_post)
      (GoEffects.on_break posts) (GoEffects.on_continue posts))
    ret_post current_env current_heap ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    (E.HSeq first_stmt second_stmt) posts ret_post current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    first_stmt second_stmt posts ret_post current_env current_heap Hwp.
  exact Hwp.
Qed.

(**
  [wp_hskip] steps a no-op statement directly into its normal continuation.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables.
  Takes [current_heap] ([Memory.heap]) which holds the heap state.
*)
Local Lemma wp_hskip :
  forall program specifications panic_post strict_mode level invariants
    posts ret_post current_env current_heap,
  GoEffects.on_normal posts current_env current_heap ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    E.HSkip posts ret_post current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    posts ret_post current_env current_heap Hnorm.
  exact Hnorm.
Qed.

(**
  [wp_hassign] steps a local assignment without unfolding the continuation.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which names the destination local.
  Takes [expression] ([E.expression]) which computes the assigned value.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables before stepping.
  Takes [current_heap] ([Memory.heap]) which holds the heap before stepping.
  Takes [next_stmt] ([H.statement]) which is the resulting heap statement.
  Takes [next_env] ([E.env]) which holds the updated local variables.
  Takes [pending] ([list H.statement]) which holds pending statements.
  Takes [catchers] ([list H.statement]) which holds deferred statements.
  Takes [exit_stack] ([list H.exit_frame]) which holds loop exit frames.
  Takes [next_heap] ([Memory.heap]) which holds the updated heap.
*)
Local Lemma wp_hassign :
  forall program specifications panic_post strict_mode level invariants
    target expression posts ret_post current_env current_heap
    next_stmt next_env pending catchers exit_stack next_heap,
  GoEffectsExt.hexec level program
    (H.HAssign target (E.lower_expr program current_env expression))
    current_env current_heap =
    H.Running next_stmt next_env pending catchers exit_stack next_heap ->
  GoEffects.on_normal posts next_env next_heap ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    (E.HAssign target expression) posts ret_post current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    target expression posts ret_post current_env current_heap
    next_stmt next_env pending catchers exit_stack next_heap Hexec Hnorm.
  cbn [GoEffectsExt.wp].
  unfold GoEffectsExt.prim4.
  rewrite Hexec.
  exact Hnorm.
Qed.

(**
  [wp_hallocate] steps a struct or local heap allocation without unfolding its
  continuation.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which names the pointer destination local.
  Takes [type_name] ([Memory.type_]) which names the allocated type.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables before stepping.
  Takes [current_heap] ([Memory.heap]) which holds the heap before stepping.
  Takes [next_stmt] ([H.statement]) which is the resulting heap statement.
  Takes [next_env] ([E.env]) which holds the updated local variables.
  Takes [pending] ([list H.statement]) which holds pending statements.
  Takes [catchers] ([list H.statement]) which holds deferred statements.
  Takes [exit_stack] ([list H.exit_frame]) which holds loop exit frames.
  Takes [next_heap] ([Memory.heap]) which holds the updated heap.
*)
Local Lemma wp_hallocate :
  forall program specifications panic_post strict_mode level invariants
    target type_name posts ret_post current_env current_heap
    next_stmt next_env pending catchers exit_stack next_heap,
  H.execute (E.heap_program program) (H.HAllocate target type_name)
    current_env [] [] [] current_heap =
    H.Running next_stmt next_env pending catchers exit_stack next_heap ->
  GoEffects.on_normal posts next_env next_heap ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    (E.HAllocate target type_name) posts ret_post current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    target type_name posts ret_post current_env current_heap
    next_stmt next_env pending catchers exit_stack next_heap Hexec Hnorm.
  cbn [GoEffectsExt.wp].
  unfold GoEffects.prim.
  rewrite Hexec.
  exact Hnorm.
Qed.

(**
  [wp_hstore] steps a heap store without unfolding its continuation.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [location] ([E.place]) which designates the destination heap address.
  Takes [expression] ([E.expression]) which computes the stored value.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables before stepping.
  Takes [current_heap] ([Memory.heap]) which holds the heap before stepping.
  Takes [next_stmt] ([H.statement]) which is the resulting heap statement.
  Takes [next_env] ([E.env]) which holds the updated local variables.
  Takes [pending] ([list H.statement]) which holds pending statements.
  Takes [catchers] ([list H.statement]) which holds deferred statements.
  Takes [exit_stack] ([list H.exit_frame]) which holds loop exit frames.
  Takes [next_heap] ([Memory.heap]) which holds the updated heap.
*)
Local Lemma wp_hstore :
  forall program specifications panic_post strict_mode level invariants
    location expression posts ret_post current_env current_heap
    next_stmt next_env pending catchers exit_stack next_heap,
  H.execute (E.heap_program program)
    (H.HStore (E.lower_place program current_env location)
      (E.lower_expr program current_env expression))
    current_env [] [] [] current_heap =
    H.Running next_stmt next_env pending catchers exit_stack next_heap ->
  GoEffects.on_normal posts next_env next_heap ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    (E.HStore location expression) posts ret_post current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    location expression posts ret_post current_env current_heap
    next_stmt next_env pending catchers exit_stack next_heap Hexec Hnorm.
  cbn [GoEffectsExt.wp].
  unfold GoEffects.prim.
  rewrite Hexec.
  exact Hnorm.
Qed.

(**
  [wp_hload] steps a heap load without unfolding its continuation.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which names the destination local.
  Takes [location] ([E.place]) which designates the source heap address.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables before stepping.
  Takes [current_heap] ([Memory.heap]) which holds the heap before stepping.
  Takes [next_stmt] ([H.statement]) which is the resulting heap statement.
  Takes [next_env] ([E.env]) which holds the updated local variables.
  Takes [pending] ([list H.statement]) which holds pending statements.
  Takes [catchers] ([list H.statement]) which holds deferred statements.
  Takes [exit_stack] ([list H.exit_frame]) which holds loop exit frames.
  Takes [next_heap] ([Memory.heap]) which holds the updated heap.
*)
Local Lemma wp_hload :
  forall program specifications panic_post strict_mode level invariants
    target location posts ret_post current_env current_heap
    next_stmt next_env pending catchers exit_stack next_heap,
  GoEffectsExt.hexec level program
    (H.HLoad target (E.lower_place program current_env location))
    current_env current_heap =
    H.Running next_stmt next_env pending catchers exit_stack next_heap ->
  GoEffects.on_normal posts next_env next_heap ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    (E.HLoad target location) posts ret_post current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    target location posts ret_post current_env current_heap
    next_stmt next_env pending catchers exit_stack next_heap Hexec Hnorm.
  cbn [GoEffectsExt.wp].
  unfold GoEffectsExt.prim4.
  rewrite Hexec.
  exact Hnorm.
Qed.

(**
  [wp_hnumeric] steps a numeric intrinsic without unfolding its continuation.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which names the destination local.
  Takes [operation] ([Numeric.operation]) which names the numeric operator.
  Takes [expressions] ([list E.expression]) which supply the operand values.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables before stepping.
  Takes [current_heap] ([Memory.heap]) which holds the heap before stepping.
  Takes [operand_values] ([list Memory.value]) which are the evaluated operands.
  Takes [result_value] ([Memory.value]) which is the numeric result.
  Takes [next_env] ([E.env]) which holds the updated local variables.
*)
Local Lemma wp_hnumeric :
  forall program specifications panic_post strict_mode level invariants
    target operation expressions posts ret_post current_env current_heap
    operand_values result_value next_env,
  E.eval_values program expressions current_env = Some operand_values ->
  Numeric.eval operation operand_values = Numeric.Result result_value ->
  H.assign_local target result_value current_env = Some next_env ->
  GoEffects.on_normal posts next_env current_heap ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    (E.HNumeric target operation expressions) posts ret_post
    current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    target operation expressions posts ret_post current_env current_heap
    operand_values result_value next_env Hev Hnum Hass Hnorm.
  cbn [GoEffectsExt.wp].
  rewrite Hev, Hnum, Hass.
  exact Hnorm.
Qed.

(**
  [wp_hif] steps a conditional statement on a concrete boolean condition.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [condition] ([E.expression]) which evaluates the branch guard.
  Takes [then_branch] ([E.statement]) which runs when [flag] is [true].
  Takes [else_branch] ([E.statement]) which runs when [flag] is [false].
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables.
  Takes [current_heap] ([Memory.heap]) which holds the heap state.
  Takes [flag] ([bool]) which is the evaluated branch condition.
*)
Local Lemma wp_hif :
  forall program specifications panic_post strict_mode level invariants
    condition then_branch else_branch posts ret_post
    current_env current_heap flag,
  E.eval_expr program condition current_env = Some (Memory.Leaf (Core.VBool flag)) ->
  (if flag
   then GoEffectsExt.wp program specifications panic_post strict_mode level
          invariants then_branch posts ret_post current_env current_heap
   else GoEffectsExt.wp program specifications panic_post strict_mode level
          invariants else_branch posts ret_post current_env current_heap) ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    (E.HIf condition then_branch else_branch) posts ret_post
    current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    condition then_branch else_branch posts ret_post
    current_env current_heap flag Hev Hbr.
  cbn [GoEffectsExt.wp].
  rewrite Hev.
  exact Hbr.
Qed.

(**
  [wp_hreturn] steps a return statement directly into the return postcondition.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [expressions] ([list E.expression]) which compute the return values.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables.
  Takes [current_heap] ([Memory.heap]) which holds the heap state.
  Takes [return_values] ([list Memory.value]) which are the evaluated results.
*)
Local Lemma wp_hreturn :
  forall program specifications panic_post strict_mode level invariants
    expressions posts ret_post current_env current_heap return_values,
  E.eval_values program expressions current_env = Some return_values ->
  ret_post return_values current_heap ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    (E.HReturn expressions) posts ret_post current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    expressions posts ret_post current_env current_heap return_values Hev Hret.
  cbn [GoEffectsExt.wp].
  rewrite Hev.
  exact Hret.
Qed.

(**
  [nth_error_snoc] reads the freshly allocated tail slot of a heap.

  Takes [Element] ([Type]) which is the list element type.
  Takes [items] ([list Element]) which is the existing heap prefix.
  Takes [item] ([Element]) which is the newly appended tail object.
*)
Local Lemma nth_error_snoc :
  forall (Element : Type) (items : list Element) (item : Element),
  nth_error (items ++ [item])%list (List.length items) = Some item.
Proof.
  intros Element items item.
  rewrite nth_error_app2 by lia.
  rewrite Nat.sub_diag.
  reflexivity.
Qed.

(**
  [put_nth_snoc] updates the freshly allocated tail slot of a heap in place.

  Takes [Element] ([Type]) which is the list element type.
  Takes [items] ([list Element]) which is the existing heap prefix.
  Takes [old_item] ([Element]) which is the previous tail object.
  Takes [new_item] ([Element]) which is the replacement tail object.
*)
Local Lemma put_nth_snoc :
  forall (Element : Type) (items : list Element) (old_item new_item : Element),
  Memory.put_nth (List.length items) new_item (items ++ [old_item])%list =
    Some (items ++ [new_item])%list.
Proof.
  intros Element items old_item new_item.
  induction items as [| head tail IH].
  - reflexivity.
  - cbn.
    rewrite IH.
    reflexivity.
Qed.

(**
  [of_Z_u32_zero] simplifies the zero-initialised [Uint32] word produced by struct
  allocation.
*)
Local Lemma of_Z_u32_zero :
  Words.of_Z Words.Uint32 0 = Words.Word Words.Uint32 0.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [u32_validb] proves [Words.value_validb] for an in-range [Uint32] word without
  invoking [lia].

  Takes [value] ([Z]) which is checked against the unsigned 32-bit range.
*)
Local Lemma u32_validb : forall value,
  0 <= value < 4294967296 ->
  Words.value_validb (Words.Word Words.Uint32 value) = true.
Proof.
  intros value Hbound.
  apply Words.value_validb_true_iff.
  unfold Words.in_range, Words.lower_bound, Words.upper_bound,
    Words.uint32_modulus.
  cbn.
  exact Hbound.
Qed.

(**
  [u32_validb_zero] discharges [Words.value_validb] for zero [Uint32] words.
*)
Local Lemma u32_validb_zero :
  Words.value_validb (Words.Word Words.Uint32 0) = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [scalar_valid_int] discharges [Memory.scalar_valid] for an in-range [TInt].

  Takes [value] ([Z]) which is checked against the signed 64-bit range.
*)
Local Lemma scalar_valid_int : forall value,
  - Core.int64_half <= value < Core.int64_half ->
  Memory.scalar_valid Core.TInt (Core.VInt value) = true.
Proof.
  intros value [Hlow Hhigh].
  cbn [Memory.scalar_valid].
  apply Bool.andb_true_iff.
  split; [apply Z.leb_le; exact Hlow | apply Z.ltb_lt; exact Hhigh].
Qed.

(**
  [scalar_valid_int_zero] discharges [Memory.scalar_valid] for [0].
*)
Local Lemma scalar_valid_int_zero :
  Memory.scalar_valid Core.TInt (Core.VInt 0) = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [eval_concrete_expr] simplifies a scalar comparison expression using linear arithmetic
  hypotheses already split in context.
*)
Local Ltac eval_concrete_expr :=
  cbn -[Words.value_validb Memory.scalar_valid];
  repeat (
    first [ rewrite of_Z_u32_zero
          | rewrite u32_validb_zero
          | rewrite scalar_valid_int_zero
          | rewrite nth_error_snoc
          | rewrite put_nth_snoc
          | progress unfold H.with_place, H.resolve_place, H.checked_address,
                            Memory.store, Memory.load, Memory.type_at,
                            Memory.field_address, Memory.address_at, Memory.bind,
                            Operations.compatible, Operations.compare
          | match goal with
            | Hbound : 0 <= ?word < 4294967296 |-
                context [Words.value_validb (Words.Word Words.Uint32 ?word)] =>
                rewrite (u32_validb word Hbound)
            | |- context [Words.value_validb (Words.Word Words.Uint32 ?word)] =>
                rewrite (u32_validb word ltac:(lia))
            | Hbound : - Core.int64_half <= ?z < Core.int64_half |-
                context [Memory.scalar_valid Core.TInt (Core.VInt ?z)] =>
                rewrite (scalar_valid_int z Hbound)
            | |- context [Memory.scalar_valid Core.TInt (Core.VInt ?z)] =>
                rewrite (scalar_valid_int z ltac:(unfold Core.int64_half; lia))
            | |- context [Z.ltb ?a ?b] =>
                first [ replace (Z.ltb a b) with true by (symmetry; apply Z.ltb_lt; lia)
                      | replace (Z.ltb a b) with false by (symmetry; apply Z.ltb_ge; lia) ]
            | |- context [Z.leb ?a ?b] =>
                first [ replace (Z.leb a b) with true by (symmetry; apply Z.leb_le; lia)
                      | replace (Z.leb a b) with false by (symmetry; apply Z.leb_gt; lia) ]
            | |- context [Z.eqb ?a ?b] =>
                first [ replace (Z.eqb a b) with true by (symmetry; apply Z.eqb_eq; lia)
                      | replace (Z.eqb a b) with false by (symmetry; apply Z.eqb_neq; lia) ]
            | |- context [Z.compare ?a ?b] =>
                first
                  [ replace (Z.compare a b) with Lt
                      by (symmetry; apply Z.compare_lt_iff; lia)
                  | replace (Z.compare a b) with Eq
                      by (symmetry; apply Z.compare_eq_iff; lia)
                  | replace (Z.compare a b) with Gt
                      by (symmetry; apply Z.compare_gt_iff; lia) ]
            end ];
    cbn -[Words.value_validb Memory.scalar_valid]);
  reflexivity.

(**
  [step_one_wp] steps a single [GoEffectsExt.wp] statement structurally without ever
  unfolding the surrounding continuation.
*)
Local Ltac step_one_wp :=
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq _ _) _ _ _ _ =>
      apply wp_hseq
  | |- GoEffectsExt.wp _ _ _ _ _ _ E.HSkip _ _ _ _ =>
      apply wp_hskip; cbn [GoEffects.on_normal]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HAssign _ _) _ _ _ _ =>
      eapply wp_hassign;
      [ eval_concrete_expr
      | cbn [GoEffects.on_normal H.update] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HAllocate _ _) _ _ _ _ =>
      eapply wp_hallocate;
      [ eval_concrete_expr
      | cbn [GoEffects.on_normal H.update] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HStore _ _) _ _ _ _ =>
      eapply wp_hstore;
      [ eval_concrete_expr
      | cbn [GoEffects.on_normal H.update] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HLoad _ _) _ _ _ _ =>
      eapply wp_hload;
      [ eval_concrete_expr
      | cbn [GoEffects.on_normal H.update] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HNumeric _ _ _) _ _ _ _ =>
      eapply wp_hnumeric;
      [ eval_concrete_expr
      | eval_concrete_expr
      | eval_concrete_expr
      | cbn [GoEffects.on_normal H.update] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HIf _ _ _) _ _ _ _ =>
      eapply wp_hif;
      [ eval_concrete_expr
      | ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HReturn _) _ _ _ _ =>
      eapply wp_hreturn;
      [ cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb];
        reflexivity
      | ]
  end.

(**
  [eligible_pre] is the entry typing precondition for [isShuffleEligible].

  Takes [args] ([GoEffects.args]) which holds the entry parameter map.
*)
Local Definition eligible_pre (args : GoEffects.args) : Prop :=
  True /\
  (0 <= Sem.int args "section.Kind" < 256)%Z /\
  (0 <= Sem.int args "section.Flags" < 256)%Z /\
  (0 <= Sem.int args "section.ID" < 65536)%Z.

(**
  [eligible_all] proves all six postconditions, panic-freedom, and progress of
  [isShuffleEligible] in a single fast structural [GoEffectsExt] pass.
*)
Local Lemma eligible_all :
  (goal_0 /\ goal_1 /\ goal_2 /\ goal_3 /\ goal_4 /\ goal_5) /\
  goal_6 /\ nostuck_goal.
Proof.
  assert (Hall :
    Triple.holds GoEffectsExt.returns_x3 body eligible_pre
      (fun args result =>
        (Sem.result_bool result = true -> (Sem.int args "section.RecordCount" >= 8)%Z) /\
        (Sem.result_bool result = true ->
          (Sem.int args "section.Kind" >= 1)%Z /\ (Sem.int args "section.Kind" <= 4)%Z) /\
        ((Sem.int args "section.RecordCount" >= 8)%Z /\
          ((Sem.int args "section.Kind" = 2)%Z \/ (Sem.int args "section.Kind" = 3)%Z) ->
          Sem.result_bool result = true) /\
        (Sem.result_bool result = true /\ (Sem.int args "section.Kind" = 1)%Z ->
          (Sem.int args "section.RecordStride" > 1)%Z /\
          (Sem.int args "section.RecordStride" <= 512)%Z) /\
        (Sem.result_bool result = true /\ (Sem.int args "section.Kind" = 4)%Z ->
          (Sem.int args "section.RecordStride" > 1)%Z /\
          (Sem.int args "section.RecordStride" <= 512)%Z) /\
        (((~ Sem.result_bool result = true /\ (Sem.int args "section.RecordCount" >= 8)%Z) /\
          (Sem.int args "section.RecordStride" > 1)%Z) /\
          (Sem.int args "section.RecordStride" <= 512)%Z ->
          (Sem.int args "section.Kind" < 1)%Z \/ (Sem.int args "section.Kind" > 4)%Z)) /\
    GoEffectsExt.never_panics_x3 body eligible_pre /\
    GoEffectsExt.never_stuck_x3 body eligible_pre).
  - apply (x3_all_of_vc body _ _ rh_specs rh_invariants); [vm_compute; reflexivity |].
    unfold eligible_pre.
    cbn [GoEffectsExt.program_vc body exported_entry GoEffects.program
         exported_program E.functions].
    split; [| exact I].
    unfold GoEffectsExt.fn_vc, GoEffects.with_entry.
    unfold body.
    cbn [exported_entry E.parameters E.function_results E.body E.result_slots
         GoEffects.entry GoEffects.spec_pre String.eqb Ascii.eqb Bool.eqb].
    rewrite ?String.eqb_refl.
    cbn [GoEffects.spec_pre].
    split; [reflexivity |].
    intros args values env0 Hargs Hprep heap Hpre.
    unfold GoEffects.Spec in Hpre.
    cbn [GoEffects.spec_pre] in Hpre.
    cbn [GoEffects.arg_values] in Hargs.
    repeat match type of Hargs with
    | context [H.lookup ?key args] =>
        let arg := fresh "arg" in
        let Hlu := fresh "Hlu" in
        destruct (H.lookup key args) as [arg |] eqn:Hlu;
        [cbn [option_map] in Hargs | discriminate Hargs]
    end.
    injection Hargs as <-.
    unfold E.prepare_function, body, exported_program in Hprep.
    cbn [exported_entry GoEffects.program E.functions H.lookup
         String.eqb Ascii.eqb Bool.eqb] in Hprep.
    try match type of Hprep with
    | context [E.function_metadata_valid ?prog ?fn] =>
        replace (E.function_metadata_valid prog fn) with true in Hprep
          by (vm_compute; reflexivity)
    end.
    cbn -[H.values_match] in Hprep.
    change (H.values_match [] []) with true in Hprep.
    cbn -[H.values_match] in Hprep.
    match type of Hprep with
    | context [H.values_match ?vs ?ts] =>
        destruct (H.values_match vs ts) eqn:Hvm; [| discriminate Hprep]
    end.
    cbn [H.values_match] in Hprep.
    inversion Hprep; subst; clear Hprep.
    repeat match type of Hvm with
    | H.values_match (_ :: _) (_ :: _) = true =>
        let Hty := fresh "Hty" in
        apply values_match_cons_inv in Hvm as [Hty Hvm]
    end.
    repeat match goal with
    | Hty : Memory.typed (Memory.Scalar Core.TInt) ?val = true |- _ =>
        is_var val;
        let integer := fresh "integer" in
        let Hbound := fresh "Hbound" in
        destruct (typed_int_inv val Hty) as [integer [-> Hbound]];
        clear Hty
    | Hty : Memory.typed (Memory.Word Words.Uint32) ?val = true |- _ =>
        is_var val;
        let word := fresh "word" in
        let Hbound := fresh "Hbound" in
        destruct (typed_u32_inv val Hty) as [word [-> Hbound]];
        clear Hty
    | Hty : Memory.typed (Memory.Word Words.Uint64) ?val = true |- _ =>
        is_var val;
        let word := fresh "word" in
        let Hbound := fresh "Hbound" in
        destruct (typed_u64_inv val Hty) as [word [-> Hbound]];
        clear Hty
    end.
    repeat match goal with
    | Hlu : H.lookup ?key args = Some _ |- _ =>
        cbn [Sem.int GoEffects.int] in *;
        rewrite ?Hlu in *
    end.
    cbn [GoEffects.int_of Words.value_integer] in *.
    repeat step_one_wp.
    let get_int key k :=
      match goal with
      | H : H.lookup key args = Some (Memory.Leaf (Core.VInt ?x)) |- _ => k x
      | H : H.lookup key args = Some (Memory.WordValue (Words.Word _ ?x)) |- _ => k x
      end in
    get_int "section.RecordCount" ltac:(fun record_count =>
    get_int "section.Kind" ltac:(fun kind =>
    get_int "section.RecordStride" ltac:(fun stride =>
      destruct (Z.ltb_spec record_count 8);
      [ repeat step_one_wp
      | repeat step_one_wp;
        destruct (Z.eqb_spec kind 1);
        [ repeat step_one_wp;
          destruct (Z.ltb_spec 1 stride);
          [ repeat step_one_wp;
            destruct (Z.leb_spec stride 512);
            repeat step_one_wp
          | repeat step_one_wp ]
        | repeat step_one_wp;
          destruct (Z.eqb_spec kind 4);
          [ repeat step_one_wp;
            destruct (Z.ltb_spec 1 stride);
            [ repeat step_one_wp;
              destruct (Z.leb_spec stride 512);
              repeat step_one_wp
            | repeat step_one_wp ]
          | repeat step_one_wp;
            destruct (Z.eqb_spec kind 2);
            [ repeat step_one_wp
            | repeat step_one_wp;
              destruct (Z.eqb_spec kind 3);
              repeat step_one_wp ] ] ] ]))).
    all: unfold GoEffects.ret_post, GoEffects.with_entry, GoEffects.Spec, body.
    all: cbn.
    all: unfold Sem.int, GoEffects.int.
    all: repeat match goal with
         | Hlu : H.lookup ?key ?a = Some _ |- context [H.lookup ?key ?a] =>
             rewrite Hlu
         end.
    all: cbn.
    all: repeat match goal with
         | |- _ /\ _ => split
         | |- _ -> _ => intro
         | Hpair : _ /\ _ |- _ => destruct Hpair
         | Hdisj : _ \/ _ |- _ => destruct Hdisj
         end.
    all: try reflexivity.
    all: try discriminate.
    all: try tauto.
    all: try congruence.
    all: try lia.
    all: try (exfalso; lia).
    all: match goal with
         | |- (?x < 1)%Z \/ (?x > 4)%Z =>
             destruct (Z_lt_dec x 1); [left; lia | right; lia]
         end.
  - destruct Hall as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [isShuffleEligible_contract] proves all six section-eligibility postconditions and
  panic-freedom for [isShuffleEligible].
*)
Theorem isShuffleEligible_contract : subject_goal.
Proof.
  destruct eligible_all as
    ((Hkind & Hwidth & Hstride & Halign & Hcount & Hsize) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [isShuffleEligible_contract_nostuck] proves progress ([never_stuck]) for
  [isShuffleEligible] under its entry typing precondition.
*)
Theorem isShuffleEligible_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 eligible_all)).
Qed.
