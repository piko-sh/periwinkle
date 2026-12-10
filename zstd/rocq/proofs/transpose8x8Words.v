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
From RocqHopper.RH Require Import ApiV2.
From Proofs.proofs.lib Require Import TileTranspose.
From RH.Subjects.proofs.transpose8x8Words Require Import
  transpose8x8Words_contract_subject.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Arguments TileTranspose.swap_groups : simpl never.

(**
  [u64_pair_ret] states that a call result consists of two valid unsigned 64-bit words.

  Takes [result] ([Sem.result]) which is the list of returned values.
*)
Local Definition u64_pair_ret (result : Sem.result) : Prop :=
  exists first_word second_word,
    result =
      [ Memory.WordValue (Words.Word Words.Uint64 first_word);
        Memory.WordValue (Words.Word Words.Uint64 second_word) ] /\
    0 <= first_word < TileTranspose.u64_mod /\
    0 <= second_word < TileTranspose.u64_mod.

(**
  [trivial_specs] assigns [swapGroups] a type-and-range-only specification used to prove
  panic freedom and stuck freedom.

  Takes [function_id] ([string]) which is the callee name queried by the checker.
*)
Local Definition trivial_specs (function_id : string) : Sem.spec :=
  if String.eqb function_id "swapGroups" then
    Sem.Spec
      (fun args => (0 <= Sem.int args "shift" < 64)%Z)
      (fun _ result => u64_pair_ret result)
  else
    Sem.no_spec.

(**
  [swap_specs] assigns [swapGroups] its exact functional specification in terms of
  [TileTranspose.swap_groups].

  Takes [function_id] ([string]) which is the callee name queried by the checker.
*)
Local Definition swap_specs (function_id : string) : Sem.spec :=
  if String.eqb function_id "swapGroups" then
    Sem.Spec
      (fun args => (0 <= Sem.int args "shift" < 64)%Z)
      (fun args result =>
        u64_pair_ret result /\
        TileTranspose.swap_groups
          (Sem.int args "a")
          (Sem.int args "b")
          (Sem.int args "shift")
          (Sem.int args "mask") =
        (Sem.result_int_at 0 result, Sem.result_int_at 1 result))
  else
    Sem.no_spec.

(**
  [values_match_cons_inv] splits a non-empty [H.values_match] check into the head type
  check and the tail check.

  Takes [head_val] ([Memory.mem_value]) which is the first value.
  Takes [tail_vals] ([list Memory.mem_value]) which are the remaining values.
  Takes [head_ty] ([Memory.mem_type]) which is the first expected type.
  Takes [tail_tys] ([list Memory.mem_type]) which are the remaining expected types.
*)
Local Lemma values_match_cons_inv : forall head_val tail_vals head_ty tail_tys,
  H.values_match (head_val :: tail_vals) (head_ty :: tail_tys) = true ->
  Memory.typed head_ty head_val = true /\ H.values_match tail_vals tail_tys = true.
Proof.
  intros head_val tail_vals head_ty tail_tys Hmatch.
  simpl in Hmatch.
  apply Bool.andb_true_iff.
  exact Hmatch.
Qed.

(**
  [typed_u64_inv] extracts the underlying bounded integer from a value typed as
  [Memory.Word Words.Uint64].

  Takes [value] ([Memory.mem_value]) which is the typed memory value.
*)
Local Lemma typed_u64_inv : forall value,
  Memory.typed (Memory.Word Words.Uint64) value = true ->
  exists word,
    value = Memory.WordValue (Words.Word Words.Uint64 word) /\
    0 <= word < TileTranspose.u64_mod.
Proof.
  intros value Htyped.
  destruct value; cbn [Memory.typed] in Htyped; try discriminate.
  match type of Htyped with
  | Words.typed _ ?word_val = true =>
      destruct word_val as [word_kind word_int];
      unfold Words.typed, Words.kind_eqb in Htyped;
      destruct word_kind; cbn in Htyped; try discriminate;
      apply Words.value_validb_true_iff in Htyped;
      unfold Words.in_range, Words.lower_bound, Words.upper_bound,
        Words.uint64_modulus, TileTranspose.u64_mod in *;
      cbn in Htyped;
      exists word_int;
      split; [reflexivity | lia]
  end.
Qed.

(**
  [u64_validb] shows that every integer in [[0, u64_mod)] satisfies [Words.validb] for
  [Words.Uint64].

  Takes [word] ([Z]) which is the unsigned 64-bit integer.
*)
Local Lemma u64_validb : forall word,
  0 <= word < TileTranspose.u64_mod ->
  Words.validb Words.Uint64 word = true.
Proof.
  intros word Hword.
  unfold Words.validb, Words.lower_bound, Words.upper_bound,
    Words.uint64_modulus, TileTranspose.u64_mod in *.
  apply Bool.andb_true_iff.
  split.
  - apply Z.leb_le.
    lia.
  - apply Z.ltb_lt.
    lia.
Qed.

(**
  [values_match_u64_cons] prepends a valid unsigned 64-bit word to a matching list of
  argument or result values.

  Takes [word] ([Z]) which is the unsigned 64-bit integer.
  Takes [tail_vals] ([list Memory.mem_value]) which are the remaining values.
  Takes [tail_tys] ([list Memory.mem_type]) which are the remaining types.
*)
Local Lemma values_match_u64_cons : forall word tail_vals tail_tys,
  0 <= word < TileTranspose.u64_mod ->
  H.values_match tail_vals tail_tys = true ->
  H.values_match
    (Memory.WordValue (Words.Word Words.Uint64 word) :: tail_vals)
    (Memory.Word Words.Uint64 :: tail_tys) = true.
Proof.
  intros word tail_vals tail_tys Hword Hrest.
  simpl.
  unfold Words.typed, Words.kind_eqb, Words.value_validb.
  cbn [Words.value_kind Words.value_integer].
  rewrite u64_validb by exact Hword.
  exact Hrest.
Qed.

(**
  [u64_same_shape] proves that any two valid unsigned 64-bit words share the same
  runtime shape.

  Takes [first_word] and [second_word] ([Z]) which are the two 64-bit integers.
*)
Local Lemma u64_same_shape : forall first_word second_word,
  0 <= first_word < TileTranspose.u64_mod ->
  0 <= second_word < TileTranspose.u64_mod ->
  H.same_shape
    (Memory.WordValue (Words.Word Words.Uint64 first_word))
    (Memory.WordValue (Words.Word Words.Uint64 second_word)) = true.
Proof.
  intros first_word second_word Hfirst Hsecond.
  simpl.
  unfold Words.kind_eqb, Words.value_validb.
  cbn [Words.value_kind Words.value_integer].
  rewrite !u64_validb by assumption.
  reflexivity.
Qed.

(**
  [assign_local_u64] evaluates [H.assign_local] for a valid unsigned 64-bit word when
  the target slot is either unbound or holds a valid unsigned 64-bit word.

  Takes [slot_name] ([string]) which is the local variable being written.
  Takes [word] ([Z]) which is the new unsigned 64-bit integer.
  Takes [env] ([E.env]) which is the current local environment.
*)
Local Lemma assign_local_u64 : forall slot_name word env,
  0 <= word < TileTranspose.u64_mod ->
  (match H.lookup slot_name env with
   | None => True
   | Some (Memory.WordValue (Words.Word Words.Uint64 old_word)) =>
       0 <= old_word < TileTranspose.u64_mod
   | Some _ => False
   end) ->
  H.assign_local slot_name (Memory.WordValue (Words.Word Words.Uint64 word)) env =
    Some (H.update slot_name (Memory.WordValue (Words.Word Words.Uint64 word)) env).
Proof.
  intros slot_name word env Hword Hlookup.
  unfold H.assign_local.
  destruct (H.lookup slot_name env) as [existing |].
  - destruct existing; try contradiction.
    match goal with
    | Hshape : match ?val with _ => _ end |- _ =>
        destruct val as [word_kind word_int];
        destruct word_kind; try contradiction;
        rewrite u64_same_shape by assumption;
        reflexivity
    end.
  - reflexivity.
Qed.

(**
  [assign_results_2] combines two sequential [H.assign_local] steps into one two-element
  [H.assign_results] call.

  Takes [name0] and [name1] ([string]) which are the two destination slots.
  Takes [val0] and [val1] ([Memory.mem_value]) which are the two result values.
  Takes [env0], [env1], and [env2] ([E.env]) which are the initial, intermediate, and
  final environments.
*)
Local Lemma assign_results_2 : forall name0 name1 val0 val1 env0 env1 env2,
  H.assign_local name0 val0 env0 = Some env1 ->
  H.assign_local name1 val1 env1 = Some env2 ->
  H.assign_results [name0; name1] [val0; val1] env0 = Some env2.
Proof.
  intros name0 name1 val0 val1 env0 env1 env2 Hfirst Hsecond.
  simpl.
  rewrite Hfirst, Hsecond.
  reflexivity.
Qed.

(**
  [norm64_eq_u64] equates unsigned 64-bit word normalisation in the Go semantics with
  [TileTranspose.u64].

  Takes [value] ([Z]) which is the integer being normalised.
*)
Local Lemma norm64_eq_u64 : forall value,
  Words.normalize Words.Uint64 value = TileTranspose.u64 value.
Proof.
  intros value.
  rewrite TileTranspose.u64_eq_mod.
  unfold Words.normalize, Words.modulus, Words.lower_bound, Words.upper_bound,
    Words.uint64_modulus, TileTranspose.u64_mod.
  cbn.
  rewrite Z.sub_0_r, Z.add_0_r.
  reflexivity.
Qed.

(**
  [norm64_pair_valid] proves that the boolean range conjunction for two normalised
  unsigned 64-bit words always evaluates to [true].

  Takes [first_val] and [second_val] ([Z]) which are the two integers before
  normalisation.
*)
Local Lemma norm64_pair_valid : forall first_val second_val,
  ((0 <=? Words.normalize Words.Uint64 first_val) &&
   (Words.normalize Words.Uint64 first_val <? 18446744073709551616) &&
   ((0 <=? Words.normalize Words.Uint64 second_val) &&
    (Words.normalize Words.Uint64 second_val <? 18446744073709551616) &&
    true))%bool = true.
Proof.
  intros first_val second_val.
  pose proof (TileTranspose.u64_bound first_val) as Hfirst.
  pose proof (TileTranspose.u64_bound second_val) as Hsecond.
  rewrite <- norm64_eq_u64 in Hfirst, Hsecond.
  unfold TileTranspose.u64_mod in Hfirst, Hsecond.
  repeat (apply Bool.andb_true_iff; split);
  try reflexivity;
  first [apply Z.leb_le | apply Z.ltb_lt];
  lia.
Qed.

(**
  [shiftr_u64_bound] proves that right-shifting an unsigned 64-bit integer by a
  non-negative amount keeps it within the unsigned 64-bit range.

  Takes [word] ([Z]) which is the unsigned 64-bit input word.
  Takes [shift_amount] ([Z]) which is the non-negative shift count.
*)
Local Lemma shiftr_u64_bound : forall word shift_amount,
  0 <= word < TileTranspose.u64_mod ->
  0 <= shift_amount ->
  0 <= Z.shiftr word shift_amount < TileTranspose.u64_mod.
Proof.
  intros word shift_amount Hword Hshift.
  rewrite Z.shiftr_div_pow2 by exact Hshift.
  pose proof (Z.pow_pos_nonneg 2 shift_amount ltac:(lia) Hshift).
  split.
  - apply Z.div_pos; lia.
  - pose proof (Z.div_le_upper_bound word (2 ^ shift_amount) word
      ltac:(lia) ltac:(nia)).
    lia.
Qed.

(**
  [wp_hseq] unfolds the weakest precondition of a sequential composition into its
  continuation form.

  Takes [prog] ([E.program]) which is the lowered Go program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [panic_ok] ([Prop]) which is the obligation on panic paths.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which maps loops to invariants.
  Takes [first_stmt] and [second_stmt] ([E.stmt]) which are the sequenced statements.
  Takes [post] ([GoEffects.posts]) which is the normal, break, and continue
  postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the local variable environment.
  Takes [heap] ([Memory.heap]) which is the heap state.
*)
Local Lemma wp_hseq prog specs panic_ok strict invs first_stmt second_stmt
    post ret_post env heap :
  GoEffects.wp prog specs panic_ok strict invs first_stmt
    (GoEffects.Posts
      (GoEffects.wp prog specs panic_ok strict invs second_stmt post ret_post)
      (GoEffects.on_break post)
      (GoEffects.on_continue post))
    ret_post env heap ->
  GoEffects.wp prog specs panic_ok strict invs
    (E.HSeq first_stmt second_stmt) post ret_post env heap.
Proof.
  exact (fun Hwp => Hwp).
Qed.

(**
  [wp_hcall] reduces the weakest precondition of a function call once its arguments
  evaluate and the callee entry environment is prepared.

  Takes [prog] ([E.program]) which is the lowered Go program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [panic_ok] ([Prop]) which is the obligation on panic paths.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which maps loops to invariants.
  Takes [dests] ([list string]) which are the destination slots.
  Takes [callee_id] ([string]) which is the called function identifier.
  Takes [arg_exprs] ([list E.expr]) which are the argument expressions.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the caller environment.
  Takes [heap] ([Memory.heap]) which is the heap state.
  Takes [arg_vals] ([list Memory.mem_value]) which are the evaluated arguments.
  Takes [callee_fn] ([E.function]) which is the resolved callee definition.
  Takes [callee_env] ([E.env]) which is the prepared callee environment.
*)
Local Lemma wp_hcall prog specs panic_ok strict invs dests callee_id arg_exprs
    post ret_post env heap arg_vals callee_fn callee_env :
  E.eval_values prog arg_exprs env = Some arg_vals ->
  E.prepare_function prog callee_id [] arg_vals = inl (callee_fn, callee_env) ->
  GoEffects.arity strict dests (E.function_results callee_fn)
    (GoEffects.spec_pre (specs callee_id) callee_env heap /\
     forall rets next_heap,
       GoEffects.spec_post (specs callee_id) callee_env heap rets next_heap ->
       GoEffects.ret_hyp strict (E.function_results callee_fn) rets
         match H.assign_results dests rets env with
         | Some next_env => GoEffects.on_normal post next_env next_heap
         | None => GoEffects.stuck strict
         end) ->
  GoEffects.wp prog specs panic_ok strict invs
    (E.HCall dests callee_id arg_exprs) post ret_post env heap.
Proof.
  intros Heval Hprep Hbody.
  cbn [GoEffects.wp].
  rewrite Heval, Hprep.
  exact Hbody.
Qed.

(**
  [wp_hreturn] discharges the weakest precondition of a return statement once its result
  expressions evaluate to values satisfying [ret_post].

  Takes [prog] ([E.program]) which is the lowered Go program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [panic_ok] ([Prop]) which is the obligation on panic paths.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which maps loops to invariants.
  Takes [ret_exprs] ([list E.expr]) which are the returned expressions.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the heap state.
  Takes [ret_vals] ([list Memory.mem_value]) which are the evaluated results.
*)
Local Lemma wp_hreturn prog specs panic_ok strict invs ret_exprs
    post ret_post env heap ret_vals :
  E.eval_values prog ret_exprs env = Some ret_vals ->
  ret_post ret_vals heap ->
  GoEffects.wp prog specs panic_ok strict invs (E.HReturn ret_exprs) post ret_post env heap.
Proof.
  intros Heval Hret.
  cbn [GoEffects.wp].
  rewrite Heval.
  exact Hret.
Qed.

(**
  [open_u64_fn] opens a function verification condition whose parameters are unsigned
  64-bit words, extracting their integer values and range bounds.
*)
Local Ltac open_u64_fn :=
  unfold GoEffects.fn_vc, GoEffects.with_entry;
  unfold body;
  cbn [exported_entry E.parameters E.function_results E.body E.result_slots
       GoEffects.entry GoEffects.spec_pre String.eqb Ascii.eqb Bool.eqb];
  rewrite ?String.eqb_refl;
  cbn [GoEffects.spec_pre swap_specs trivial_specs];
  split; [reflexivity |];
  intros args arg_vals init_env Hargs Hprep heap Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  repeat match type of Hargs with
  | context [H.lookup ?key args] =>
      let val := fresh "arg" in
      let Hlu := fresh "Hlu" in
      destruct (H.lookup key args) as [val |] eqn:Hlu;
      [cbn [option_map] in Hargs | discriminate Hargs]
  end;
  injection Hargs as <-;
  unfold E.prepare_function, body, exported_program in Hprep;
  cbn [exported_entry GoEffects.program E.functions H.lookup
       String.eqb Ascii.eqb Bool.eqb] in Hprep;
  match type of Hprep with
  | context [E.function_metadata_valid ?prog ?fn] =>
      replace (E.function_metadata_valid prog fn) with true in Hprep
        by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  change (H.values_match [] []) with true in Hprep;
  cbn -[H.values_match] in Hprep;
  let Hvm := fresh "Hvm" in
  match type of Hprep with
  | context [H.values_match ?vals ?tys] =>
      destruct (H.values_match vals tys) eqn:Hvm; [| discriminate Hprep]
  end;
  inversion Hprep; subst; clear Hprep;
  repeat match type of Hvm with
  | H.values_match (_ :: _) (_ :: _) = true =>
      let Hty := fresh "Hty" in
      apply values_match_cons_inv in Hvm as [Hty Hvm]
  end;
  repeat match goal with
  | Hty : Memory.typed (Memory.Word Words.Uint64) ?val = true |- _ =>
      is_var val;
      let word := fresh "word" in
      let Hword := fresh "Hword" in
      destruct (typed_u64_inv val Hty) as [word [-> Hword]];
      clear Hty
  end;
  unfold Sem.int, GoEffects.int in *;
  repeat match goal with
  | Hlu : H.lookup ?key ?env = Some _ |- context [H.lookup ?key ?env] =>
      rewrite Hlu
  end;
  repeat match goal with
  | Hlu : H.lookup ?key ?env = Some _, Hctx : context [H.lookup ?key ?env] |- _ =>
      rewrite Hlu in Hctx
  end;
  cbn [GoEffects.int_of Words.value_integer] in *.

(**
  [step_swap_call] symbolically advances through one call to [swapGroups], checking its
  preconditions and binding its two unsigned 64-bit results.
*)
Local Ltac step_swap_call :=
  apply wp_hseq;
  eapply wp_hcall;
  [ cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb];
    reflexivity
  | unfold E.prepare_function, exported_program;
    cbn [E.functions H.lookup String.eqb Ascii.eqb Bool.eqb];
    match goal with
    | |- context [E.function_metadata_valid ?prog ?fn] =>
        replace (E.function_metadata_valid prog fn) with true
          by (vm_compute; reflexivity)
    end;
    cbn [Nat.eqb List.length map snd E.captures E.parameters E.function_results
         H.bind_parameters app];
    change (H.values_match [] []) with true;
    match goal with
    | |- context [H.values_match ?vals ?tys] =>
        let Hvmc := fresh "Hvmc" in
        assert (Hvmc : H.values_match vals tys = true) by
          (repeat (apply values_match_u64_cons; [unfold TileTranspose.u64_mod in *; lia |]);
           reflexivity);
        rewrite Hvmc;
        clear Hvmc
    end;
    reflexivity
  | cbn [GoEffects.arity E.function_results];
    split;
    [ unfold GoEffects.spec_pre, GoEffects.Spec, swap_specs, trivial_specs;
      cbn;
      try exact I;
      lia
    |];
    let rets := fresh "rets" in
    let next_heap := fresh "next_heap" in
    let Hpost := fresh "Hpost" in
    intros rets next_heap Hpost;
    unfold GoEffects.ret_hyp;
    try intros _;
    unfold GoEffects.spec_post, GoEffects.Spec, swap_specs, trivial_specs in Hpost;
    cbn -[TileTranspose.swap_groups TileTranspose.u64_mod u64_pair_ret] in Hpost;
    let out_l := fresh "out_l" in
    let out_r := fresh "out_r" in
    let Hout_l := fresh "Hout_l" in
    let Hout_r := fresh "Hout_r" in
    first
      [ destruct Hpost as [(out_l & out_r & -> & Hout_l & Hout_r) Hpost];
        cbn -[TileTranspose.swap_groups TileTranspose.u64_mod] in Hpost
      | destruct Hpost as (out_l & out_r & -> & Hout_l & Hout_r) ];
    erewrite assign_results_2;
    [
    | apply assign_local_u64;
      [ exact Hout_l
      | cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        first [exact I | assumption] ]
    | apply assign_local_u64;
      [ exact Hout_r
      | cbn [H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
        first [exact I | assumption] ] ];
    cbn [GoEffects.on_normal H.update] ].

(**
  [solve_swap_fn] discharges the helper verification condition generated for the
  in-module [swapGroups] callee.
*)
Local Ltac solve_swap_fn :=
  cbn -[Core.normalize64 Words.normalize Z.shiftl Z.shiftr Z.land Z.lor
        Z.lxor Z.ldiff Z.lnot];
  rh_fx_unfold_vc;
  autounfold with rh_unfold in *;
  cbn -[Core.normalize64 Words.normalize Z.shiftl Z.shiftr Z.land Z.lor
        Z.lxor Z.ldiff Z.lnot];
  repeat (rh_fx_step_with rh_fx_never);
  try exact I;
  try reflexivity;
  try discriminate;
  try lia;
  lazymatch goal with
  | |- u64_pair_ret _ =>
      unfold u64_pair_ret;
      eexists _, _;
      split;
      [ reflexivity
      | split; rewrite norm64_eq_u64; apply TileTranspose.u64_bound ]
  | |- (_ && _)%bool = true =>
      exact (norm64_pair_valid _ _)
  | |- _ =>
      unfold TileTranspose.swap_groups, TileTranspose.u64_mod in *;
      repeat match goal with
      | |- context [Words.normalize Words.Uint64 (Z.shiftl ?word ?shift_amount)] =>
          rewrite (norm64_eq_u64 (Z.shiftl word shift_amount))
      end;
      repeat match goal with
      | |- context [Words.normalize Words.Uint64 (Z.shiftr ?word ?shift_amount)] =>
          rewrite (rh_normalize_uint64_id (Z.shiftr word shift_amount)) by
            (apply shiftr_u64_bound; unfold TileTranspose.u64_mod in *; lia)
      | |- context [Words.normalize Words.Uint64 (Z.land ?lhs ?rhs)] =>
          rewrite (rh_normalize_uint64_id (Z.land lhs rhs)) by
            (apply TileTranspose.land_u64_bound;
             [ apply Z.lxor_nonneg;
               split; intro; try apply Z.shiftr_nonneg; lia
             | unfold TileTranspose.u64_mod in *; lia ])
      | |- context [Words.normalize Words.Uint64 (Z.lxor ?lhs ?rhs)] =>
          rewrite (rh_normalize_uint64_id (Z.lxor lhs rhs)) by
            (apply TileTranspose.lxor_u64_bound;
             first
               [ apply TileTranspose.u64_bound
               | apply shiftr_u64_bound; unfold TileTranspose.u64_mod in *; lia
               | apply TileTranspose.land_u64_bound;
                 [ apply Z.lxor_nonneg;
                   split; intro; try apply Z.shiftr_nonneg; lia
                 | unfold TileTranspose.u64_mod in *; lia ]
               | unfold TileTranspose.u64_mod in *; lia ])
      end;
      reflexivity
  end.

(**
  [step_transpose_body] steps through all twelve [swapGroups] calls and the final
  eight-word return of [transpose8x8Words].
*)
Local Ltac step_transpose_body :=
  do 12 step_swap_call;
  eapply wp_hreturn;
  [ cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb];
    reflexivity
  |];
  cbn [GoEffects.ret_post];
  try (split;
    [ repeat (apply values_match_u64_cons; [unfold TileTranspose.u64_mod in *; lia |]);
      reflexivity
    |]);
  cbn [String.eqb Ascii.eqb Bool.eqb];
  unfold GoEffects.spec_post, GoEffects.Spec, swap_specs, trivial_specs;
  cbn [String.eqb Ascii.eqb Bool.eqb Sem.result_int_at GoEffects.result_int_at
       nth_error GoEffects.int_of Words.value_integer];
  unfold Sem.int, GoEffects.int in *;
  repeat match goal with
  | Hlu : H.lookup ?key ?env = Some _ |- context [H.lookup ?key ?env] =>
      rewrite Hlu
  end;
  repeat match goal with
  | Hlu : H.lookup ?key ?env = Some _, Hctx : context [H.lookup ?key ?env] |- _ =>
      rewrite Hlu in Hctx
  end;
  cbn [GoEffects.int_of Words.value_integer] in *;
  try exact I.

(**
  [transpose8x8Words_contract] proves all eight column-packing postconditions and panic
  freedom for [transpose8x8Words].
*)
Theorem transpose8x8Words_contract : subject_goal.
Proof.
  assert (Hgoals :
    (goal_0 /\ goal_1 /\ goal_2 /\ goal_3 /\
     goal_4 /\ goal_5 /\ goal_6 /\ goal_7) /\ goal_8).
  - split.
    + rh_subject_combine.
      apply (GoEffects.triple_of_vc _ _ _ swap_specs rh_invariants).
      cbn [GoEffects.program_vc body GoEffects.program exported_program E.functions].
      split; [| split; [| exact I]];
      open_u64_fn;
      lazymatch goal with
      | |- context [E.HCall _ "swapGroups" _] => step_transpose_body
      | _ => solve_swap_fn
      end.
      match goal with
      | |- context
          [Z.lor
            (Z.lor
              (Z.lor
                (Z.lor
                  (Z.lor
                    (Z.lor
                      (Z.lor (Z.land ?row0 255) (Z.shiftl (Z.land ?row1 255) 8))
                      (Z.shiftl (Z.land ?row2 255) 16))
                    (Z.shiftl (Z.land ?row3 255) 24))
                  (Z.shiftl (Z.land ?row4 255) 32))
                (Z.shiftl (Z.land ?row5 255) 40))
              (Z.shiftl (Z.land ?row6 255) 48))
            (Z.shiftl (Z.land ?row7 255) 56)] =>
          is_var row0;
          pose proof (TileTranspose.transpose8x8_pack_eq
            row0 row1 row2 row3 row4 row5 row6 row7
            ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
            ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Htp
      end.
      unfold TileTranspose.transpose8x8, TileTranspose.byte_mask,
        TileTranspose.pair_mask, TileTranspose.word_mask in Htp.
      repeat match goal with
      | Hsg : TileTranspose.swap_groups ?left ?right ?shift ?mask = (?out_l, ?out_r) |- _ =>
          rewrite Hsg in Htp;
          cbv beta iota in Htp;
          clear Hsg
      end.
      injection Htp as Ho0 Ho1 Ho2 Ho3 Ho4 Ho5 Ho6 Ho7.
      unfold TileTranspose.pack_col, TileTranspose.byte_at
        in Ho0, Ho1, Ho2, Ho3, Ho4, Ho5, Ho6, Ho7.
      cbn [Z.mul] in Ho0, Ho1, Ho2, Ho3, Ho4, Ho5, Ho6, Ho7.
      rewrite !Z.shiftr_0_r in Ho0.
      repeat split;
      first
        [ exact Ho0 | exact Ho1 | exact Ho2 | exact Ho3
        | exact Ho4 | exact Ho5 | exact Ho6 | exact Ho7 ].
    + unfold goal_8, Sem.never_panics.
      apply (GoEffects.nopanic_of_vc body _ trivial_specs rh_invariants).
      cbn [GoEffects.program_vc body GoEffects.program exported_program E.functions].
      split; [| split; [| exact I]];
      open_u64_fn;
      lazymatch goal with
      | |- context [E.HCall _ "swapGroups" _] => step_transpose_body
      | _ => solve_swap_fn
      end.
  - unfold subject_goal.
    tauto.
Qed.

(**
  [transpose8x8Words_contract_nostuck] proves that [transpose8x8Words] never gets stuck
  under its contract preconditions.
*)
Theorem transpose8x8Words_contract_nostuck : nostuck_goal.
Proof.
  unfold nostuck_goal, Sem.never_stuck.
  apply (GoEffects.nostuck_of_vc body _ (fun _ _ => True) True
    trivial_specs rh_invariants).
  - vm_compute.
    reflexivity.
  - cbn [GoEffects.program_vc body GoEffects.program exported_program E.functions].
    split; [| split; [| exact I]].
    + open_u64_fn.
      step_transpose_body.
    + unfold GoEffects.fn_vc, GoEffects.with_entry.
      unfold body.
      rh_fx_unfold_vc.
      autounfold with rh_unfold in *.
      rh_fx_reduce_vc.
      rh_fx_step_dispatch;
        try exact I;
        try reflexivity;
        try discriminate;
        try lia;
        first
          [ rh_fx_finish
          | unfold u64_pair_ret;
            eexists _, _;
            split;
            [ reflexivity
            | split; rewrite norm64_eq_u64; apply TileTranspose.u64_bound ] ].
Qed.
