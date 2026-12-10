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
From RocqHopper.Spec Require Import RSE.
From RocqHopper.RH Require Import ApiV2Slices.
From RocqHopper.Profiles.Go Require Import GoEffectsTotal.
From RH.Subjects.proofs.commonPrefixLength Require Import commonPrefixLength_contract_subject.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [rse_length_of_string] reduces the [RSE.length] of a byte-decoded string to its
  [String.length].

  Takes [text] ([string]) which supplies the raw bytes.
*)
Local Lemma rse_length_of_string : forall text,
  RSE.length
    (RSE.of_list
      (map (fun ch : Ascii.ascii => Z.of_nat (Ascii.nat_of_ascii ch))
        (Strings.String.list_ascii_of_string text))) =
  Z.of_nat (String.length text).
Proof.
  intro text.
  unfold RSE.length, RSE.of_list.
  rewrite List.length_map.
  f_equal.
  induction text as [| ch rest IH].
  - reflexivity.
  - cbn.
    f_equal.
    exact IH.
Qed.

(**
  [nth_ascii_byte_range] bounds any byte extracted from an ASCII character list to the
  unsigned byte interval [0, 256).

  Takes [index] ([nat]) which selects the byte position.
  Takes [chars] ([list Ascii.ascii]) which holds the string bytes.
*)
Local Lemma nth_ascii_byte_range : forall (index : nat) (chars : list Ascii.ascii),
  0 <= nth index
    (map (fun ch : Ascii.ascii => Z.of_nat (Ascii.nat_of_ascii ch)) chars) 0 < 256.
Proof.
  intros index chars.
  revert index.
  induction chars as [| head tail IH]; intros [| next]; cbn.
  - lia.
  - lia.
  - pose proof (Ascii.nat_ascii_bounded head).
    lia.
  - apply IH.
Qed.

(**
  [prefix_loop_inv] maintains the range cursor, upper bound, and slice length bounds
  across every iteration of [commonPrefixLength].

  Takes [entry_env] ([E.env]) which holds the entry parameter bindings.
  Takes [current_env] ([E.env]) which holds the current local registers.
  Takes [current_heap] ([Memory.heap]) which holds the current heap state.
*)
Local Definition prefix_loop_inv (entry_env current_env : E.env)
    (current_heap : Memory.heap) : Prop :=
  GoEffects.typed_local current_env "limit" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "index" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "#t5" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "#t6" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "#t7" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "#t8" (Memory.Scalar Core.TInt) /\
  Sem.local_int current_env "#t5" = Sem.local_int current_env "limit" /\
  0 <= Sem.local_int current_env "#t6" <= Sem.local_int current_env "limit" /\
  0 <= Sem.local_int current_env "limit" <= 255 /\
  Sem.local_int current_env "limit" <= RSE.length (Sem.local_seq entry_env "previous") /\
  Sem.local_int current_env "limit" <= RSE.length (Sem.local_seq entry_env "current").

Local Hint Unfold prefix_loop_inv : rh_unfold.

(**
  [prefix_invariants] attaches [prefix_loop_inv] to loop 0 of [commonPrefixLength].

  Takes [function_name] ([string]) which names the target function.
  Takes [entry_env] ([E.env]) which holds the entry parameter bindings.
*)
Local Definition prefix_invariants (function_name : string) (entry_env : E.env)
    : GoEffects.invariants :=
  if String.eqb function_name "commonPrefixLength" then
    [(Sem.loop_of body "commonPrefixLength" 0, prefix_loop_inv entry_env)]
  else
    [].

(**
  [prefix_measures] defines the strictly decreasing range-loop variant [#t5 - #t6] for
  [commonPrefixLength].

  Takes [function_name] ([string]) which names the target function.
  Takes [entry_env] ([E.env]) which holds the entry parameter bindings.
*)
Local Definition prefix_measures (function_name : string) (entry_env : E.env)
    : GoEffectsTotal.measures :=
  if String.eqb function_name "commonPrefixLength" then
    [(Sem.loop_of body "commonPrefixLength" 0,
      fun current_env _ =>
        Sem.local_int current_env "#t5" - Sem.local_int current_env "#t6")]
  else
    [].

(**
  [prefix_ranks] assigns a flat call rank to [commonPrefixLength].

  Takes [function_name] ([string]) which names the target function.
*)
Local Definition prefix_ranks (function_name : string) : GoEffectsTotal.rank :=
  if String.eqb function_name "commonPrefixLength" then
    GoEffectsTotal.Rank 1 (fun _ _ => 0)
  else
    GoEffectsTotal.no_rank.

(**
  [close_prefix_vcs] closes the residual arithmetic and typing subgoals for
  [commonPrefixLength].
*)
Local Ltac close_prefix_vcs :=
  unfold prefix_loop_inv, GoEffects.typed_local in *;
  repeat match goal with
  | |- _ /\ _ => split
  | H : _ /\ _ |- _ => destruct H
  end;
  rewrite ?rse_length_of_string in *;
  cbn [H.lookup String.eqb Ascii.eqb Bool.eqb Memory.typed Memory.scalar_valid] in *;
  repeat match goal with
  | |- context [Core.normalize64 ?x] =>
      rewrite (Core.normalize64_identity x)
        by (unfold Core.signed64, Core.int64_half in *; lia)
  | H : context [Core.normalize64 ?x] |- _ =>
      rewrite (Core.normalize64_identity x) in H
        by (unfold Core.signed64, Core.int64_half in *; lia)
  end;
  repeat match goal with
  | |- context [nth ?index (map ?converter ?chars) 0] =>
      let byte_val := fresh "byte_val" in
      let Hbyte := fresh "Hbyte" in
      assert (Hbyte : 0 <= nth index (map converter chars) 0 < 256)
        by apply nth_ascii_byte_range;
      set (byte_val := nth index (map converter chars) 0) in *
  | _ : context [nth ?index (map ?converter ?chars) 0] |- _ =>
      let byte_val := fresh "byte_val" in
      let Hbyte := fresh "Hbyte" in
      assert (Hbyte : 0 <= nth index (map converter chars) 0 < 256)
        by apply nth_ascii_byte_range;
      set (byte_val := nth index (map converter chars) 0) in *
  end;
  unfold Core.int64_half in *;
  try (apply Bool.andb_true_iff;
       split; [apply Z.leb_le | apply Z.ltb_lt];
       lia);
  try reflexivity;
  try assumption;
  try lia;
  try (exfalso; lia).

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
  [wp_hseq_cut] splits a sequential composition at an intermediate state assertion
  [mid_inv] so branching code in [first_stmt] does not duplicate the verification of
  [second_stmt].

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_post] ([Prop]) which constrains panic exits.
  Takes [strict_mode] ([bool]) which selects strict no-stuck checking.
  Takes [level] ([nat]) which selects the semantics extension level.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [first_stmt] ([E.stmt]) which executes first.
  Takes [second_stmt] ([E.stmt]) which executes afterwards.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([list Memory.value -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables.
  Takes [current_heap] ([Memory.heap]) which holds the heap state.
  Takes [mid_inv] ([E.env -> Memory.heap -> Prop]) which bridges [first_stmt] and
  [second_stmt].
*)
Local Lemma wp_hseq_cut :
  forall program specifications panic_post strict_mode level invariants
    first_stmt second_stmt posts ret_post current_env current_heap mid_inv,
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    first_stmt
    (GoEffects.Posts mid_inv (GoEffects.on_break posts) (GoEffects.on_continue posts))
    ret_post current_env current_heap ->
  (forall mid_env mid_heap, mid_inv mid_env mid_heap ->
    GoEffectsExt.wp program specifications panic_post strict_mode level invariants
      second_stmt posts ret_post mid_env mid_heap) ->
  GoEffectsExt.wp program specifications panic_post strict_mode level invariants
    (E.HSeq first_stmt second_stmt) posts ret_post current_env current_heap.
Proof.
  intros program specifications panic_post strict_mode level invariants
    first_stmt second_stmt posts ret_post current_env current_heap mid_inv
    Hfirst Hsecond.
  cbn [GoEffectsExt.wp].
  eapply GoEffectsExt.wp_mono; [| | exact Hfirst].
  - split; [exact Hsecond | split; intros env_item heap_item Hpost; exact Hpost].
  - intros ret_vals heap_item Hret; exact Hret.
Qed.

(**
  [twp_mono] proves monotonicity of [GoEffectsTotal.twp] with respect to normal, break,
  continue, and return postconditions.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [rank_level] ([nat]) which is the caller rank level.
  Takes [rank_value] ([Z]) which is the caller rank measure.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [measures] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [stmt] ([E.stmt]) which is the statement being verified.
  Takes [posts_low] ([GoEffects.posts]) which are the stronger continuations.
  Takes [posts_high] ([GoEffects.posts]) which are the weaker continuations.
  Takes [ret_low] ([GoEffects.result -> Memory.heap -> Prop]) which is the stronger
  return postcondition.
  Takes [ret_high] ([GoEffects.result -> Memory.heap -> Prop]) which is the weaker
  return postcondition.
  Takes [current_env] ([E.env]) which holds the local variables.
  Takes [current_heap] ([Memory.heap]) which holds the heap state.
*)
Local Lemma twp_mono :
  forall program specifications ranks rank_level rank_value invariants measures
    stmt posts_low posts_high ret_low ret_high current_env current_heap,
  GoEffects.posts_le posts_low posts_high ->
  (forall ret_vals heap_item, ret_low ret_vals heap_item -> ret_high ret_vals heap_item) ->
  GoEffectsTotal.twp program specifications ranks rank_level rank_value
    invariants measures stmt posts_low ret_low current_env current_heap ->
  GoEffectsTotal.twp program specifications ranks rank_level rank_value
    invariants measures stmt posts_high ret_high current_env current_heap.
Proof.
  intros program specifications ranks rank_level rank_value invariants measures stmt.
  induction stmt as
    [| name rhs | first IHfirst second IHsecond | condition yes IHyes no IHno
     | condition loop_body IHbody post IHpost | | | results | names id arguments
     | names callee arguments | callee arguments | payload | name
     | name ok target value | name id | name location | location rhs
     | name location id | name op arguments];
    intros posts_low posts_high ret_low ret_high current_env current_heap HQ HR Htwp;
    cbn [GoEffectsTotal.twp] in *;
    try exact Htwp;
    try (eapply GoEffects.prim_mono; eassumption);
    try (eapply GoEffectsExt.prim4_mono; eassumption);
    try (eapply GoEffects.awp_mono; eassumption).
  - destruct HQ as (Hnorm & _ & _).
    apply Hnorm, Htwp.
  - refine (IHfirst _ _ ret_low ret_high current_env current_heap _ HR Htwp).
    destruct HQ as (Hnorm & Hbrk & Hcont).
    split; [| split]; cbn; [| exact Hbrk | exact Hcont].
    intros mid_env mid_heap Hmid.
    exact (IHsecond posts_low posts_high ret_low ret_high mid_env mid_heap
      (conj Hnorm (conj Hbrk Hcont)) HR Hmid).
  - destruct (E.eval_expr program condition current_env) as [cond_val |]; try exact Htwp.
    destruct cond_val; try exact Htwp.
    destruct v; try exact Htwp.
    destruct b.
    + exact (IHyes posts_low posts_high ret_low ret_high current_env current_heap
        HQ HR Htwp).
    + exact (IHno posts_low posts_high ret_low ret_high current_env current_heap
        HQ HR Htwp).
  - destruct Htwp as [Hinv Hloop].
    split; [exact Hinv |].
    destruct HQ as (Hnorm & _ & _).
    intros loop_env loop_heap Hinv' Hagree.
    specialize (Hloop loop_env loop_heap Hinv' Hagree).
    destruct (E.eval_expr program condition loop_env) as [cond_val |]; try exact Hloop.
    destruct cond_val; try exact Hloop.
    destruct v; try exact Hloop.
    destruct b; [| apply Hnorm, Hloop].
    destruct Hloop as [Hmeas Hbody].
    split; [exact Hmeas |].
    set (inv_pred := GoEffects.inv_lookup invariants
      (E.HFor condition loop_body post)) in *.
    set (meas_fn := GoEffectsTotal.meas_lookup measures
      (E.HFor condition loop_body post)) in *.
    assert (Hpost_mono : forall post_env post_heap,
      GoEffectsTotal.twp program specifications ranks rank_level rank_value
        invariants measures post
        (GoEffects.Posts
          (fun next_env next_heap =>
            inv_pred next_env next_heap /\
            meas_fn next_env next_heap < meas_fn loop_env loop_heap)
          (GoEffects.on_normal posts_low) (fun _ _ => False))
        ret_low post_env post_heap ->
      GoEffectsTotal.twp program specifications ranks rank_level rank_value
        invariants measures post
        (GoEffects.Posts
          (fun next_env next_heap =>
            inv_pred next_env next_heap /\
            meas_fn next_env next_heap < meas_fn loop_env loop_heap)
          (GoEffects.on_normal posts_high) (fun _ _ => False))
        ret_high post_env post_heap).
    {
      intros post_env post_heap Hpost.
      refine (IHpost _ _ ret_low ret_high post_env post_heap _ HR Hpost).
      split; [| split]; cbn; auto.
    }
    refine (IHbody _ _ ret_low ret_high loop_env loop_heap _ HR Hbody).
    split; [| split]; cbn; auto.
  - destruct HQ as (_ & Hbrk & _).
    apply Hbrk, Htwp.
  - destruct HQ as (_ & _ & Hcont).
    apply Hcont, Htwp.
  - destruct (E.eval_values program results current_env);
      [apply HR, Htwp | exact Htwp].
  - destruct HQ as (Hnorm & _ & _).
    destruct (SliceOps.slice_call program id) as [slice_op |].
    {
      destruct (E.eval_values program arguments current_env) as [vals |];
        [| exact Htwp].
      unfold GoEffectsExt.swp5 in *.
      intro growth.
      specialize (Htwp growth).
      destruct (SliceOps.eval growth slice_op vals current_heap)
        as [res_vals next_heap | | ]; try exact Htwp.
      destruct (GoEffectsExt.w_results GoEffectsTotal.top_level names res_vals
        current_env); [apply Hnorm, Htwp | exact Htwp].
    }
    destruct (StringOps3.string_call program id) as [str3_op |].
    {
      destruct (E.eval_values program arguments current_env) as [vals |];
        [| exact Htwp].
      unfold GoEffectsExt.swp3 in *.
      destruct (StringOps3.eval str3_op vals) as [res_vals | | ]; try exact Htwp.
      destruct (GoEffectsExt.w_results GoEffectsTotal.top_level names res_vals
        current_env); [apply Hnorm, Htwp | exact Htwp].
    }
    destruct (StringOps2.string_call program id) as [str2_op |].
    {
      destruct (E.eval_values program arguments current_env) as [vals |];
        [| exact Htwp].
      unfold GoEffectsExt.swp2 in *.
      destruct (StringOps2.eval str2_op vals) as [res_vals | | ]; try exact Htwp.
      destruct (GoEffectsExt.w_results GoEffectsTotal.top_level names res_vals
        current_env); [apply Hnorm, Htwp | exact Htwp].
    }
    destruct (StringOps.string_call program id) as [str_op |].
    {
      destruct (E.eval_values program arguments current_env) as [vals |];
        [| exact Htwp].
      unfold GoEffectsExt.swp in *.
      destruct (StringOps.eval str_op vals) as [res_val | | | ]; try exact Htwp.
      destruct names as [| target [| ]]; try exact Htwp.
      destruct (GoEffectsExt.w_local GoEffectsTotal.top_level target res_val
        current_env); [apply Hnorm, Htwp | exact Htwp].
    }
    destruct (E.eval_values program arguments current_env) as [vals |];
      [| exact Htwp].
    destruct (E.prepare_function program id [] vals) as [[callee_fn callee_env] |];
      [| exact Htwp].
    destruct Htwp as (Hpre & Hrank & Hpost).
    split; [exact Hpre | split; [exact Hrank |]].
    intros ret_vals next_heap Hret_post.
    specialize (Hpost ret_vals next_heap Hret_post).
    destruct (GoEffectsExt.w_results GoEffectsTotal.top_level names ret_vals
      current_env); [apply Hnorm, Hpost | exact Hpost].
  - destruct HQ as (Hnorm & _ & _).
    destruct (E.eval_values program arguments current_env) as [vals |];
      [| exact Htwp].
    destruct (Numeric.eval op vals) as [res_val | | ]; try exact Htwp.
    destruct (H.assign_local name res_val current_env);
      [apply Hnorm, Htwp | exact Htwp].
Qed.

(**
  [twp_hseq_cut] splits a total-correctness sequential composition at [mid_inv] so
  branching setup code does not duplicate the verification of the loop.

  Takes [program] ([E.program]) which holds the lowered functions.
  Takes [specifications] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [rank_level] ([nat]) which is the caller rank level.
  Takes [rank_value] ([Z]) which is the caller rank measure.
  Takes [invariants] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [measures] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [first_stmt] ([E.stmt]) which executes first.
  Takes [second_stmt] ([E.stmt]) which executes afterwards.
  Takes [posts] ([GoEffects.posts]) which supplies exit continuations.
  Takes [ret_post] ([GoEffects.result -> Memory.heap -> Prop]) which constrains return
  values.
  Takes [current_env] ([E.env]) which holds the local variables.
  Takes [current_heap] ([Memory.heap]) which holds the heap state.
  Takes [mid_inv] ([E.env -> Memory.heap -> Prop]) which bridges [first_stmt] and
  [second_stmt].
*)
Local Lemma twp_hseq_cut :
  forall program specifications ranks rank_level rank_value invariants measures
    first_stmt second_stmt posts ret_post current_env current_heap mid_inv,
  GoEffectsTotal.twp program specifications ranks rank_level rank_value
    invariants measures first_stmt
    (GoEffects.Posts mid_inv (GoEffects.on_break posts) (GoEffects.on_continue posts))
    ret_post current_env current_heap ->
  (forall mid_env mid_heap, mid_inv mid_env mid_heap ->
    GoEffectsTotal.twp program specifications ranks rank_level rank_value
      invariants measures second_stmt posts ret_post mid_env mid_heap) ->
  GoEffectsTotal.twp program specifications ranks rank_level rank_value
    invariants measures (E.HSeq first_stmt second_stmt) posts ret_post
    current_env current_heap.
Proof.
  intros program specifications ranks rank_level rank_value invariants measures
    first_stmt second_stmt posts ret_post current_env current_heap mid_inv
    Hfirst Hsecond.
  cbn [GoEffectsTotal.twp].
  eapply twp_mono; [| | exact Hfirst].
  - split; [exact Hsecond | split; intros env_item heap_item Hpost; exact Hpost].
  - intros ret_vals heap_item Hret; exact Hret.
Qed.

(**
  [prefix_after_min] captures the state established by [min(...)] immediately before the
  range-loop setup in [commonPrefixLength].

  Takes [entry_env] ([E.env]) which holds the entry parameter bindings.
  Takes [current_env] ([E.env]) which holds the local variables after [min].
  Takes [current_heap] ([Memory.heap]) which holds the heap state.
*)
Local Definition prefix_after_min (entry_env current_env : E.env)
    (current_heap : Memory.heap) : Prop :=
  GoEffects.typed_local current_env "limit" (Memory.Scalar Core.TInt) /\
  0 <= Sem.local_int current_env "limit" <= 255 /\
  Sem.local_int current_env "limit" <= RSE.length (Sem.local_seq entry_env "previous") /\
  Sem.local_int current_env "limit" <= RSE.length (Sem.local_seq entry_env "current") /\
  H.lookup "previous" current_env = H.lookup "previous" entry_env /\
  H.lookup "current" current_env = H.lookup "current" entry_env /\
  H.lookup "index" current_env = H.lookup "index" entry_env /\
  H.lookup "#t5" current_env = H.lookup "#t5" entry_env /\
  H.lookup "#t6" current_env = H.lookup "#t6" entry_env /\
  H.lookup "#t7" current_env = H.lookup "#t7" entry_env /\
  H.lookup "#t8" current_env = H.lookup "#t8" entry_env.

Local Hint Unfold prefix_after_min : rh_unfold.

(**
  [prefix_safety_and_bounds] proves both result-bound postconditions, panic-freedom, and
  progress of [commonPrefixLength] in a single pass.
*)
Local Lemma prefix_safety_and_bounds :
  (goal_0 /\ goal_1) /\ goal_2 /\ nostuck_goal.
Proof.
  assert (Hall :
    Triple.holds GoEffectsExt.returns_x3 body (fun _ => True)
      (fun args result =>
        ((Sem.result_int result >= 0)%Z /\ (Sem.result_int result <= 255)%Z) /\
        ((Sem.result_int result <= RSE.length (Sem.seq args "previous"))%Z /\
         (Sem.result_int result <= RSE.length (Sem.seq args "current"))%Z)) /\
    GoEffectsExt.never_panics_x3 body (fun _ => True) /\
    GoEffectsExt.never_stuck_x3 body (fun _ => True)).
  - apply (x3_all_of_vc body _ _ rh_specs prefix_invariants);
      [vm_compute; reflexivity |].
    cbn -[GoEffectsExt.wp Core.normalize64 Words.normalize Z.shiftl Z.shiftr
          Z.land Z.lor Z.lxor Z.ldiff Z.lnot].
    rh_fx_unfold_vc.
    split; [| exact I].
    split; [reflexivity |].
    intros args values entry_env Hargs Hprep entry_heap Hpre.
    eapply wp_hseq_cut with (mid_inv := prefix_after_min entry_env).
    + autounfold with rh_unfold in *.
      rh_fx_reduce_vc.
      repeat (rh_fx_step_lean_with rh_fx_strings3).
      rh_subject_vc_clean.
      all: close_prefix_vcs.
    + intros mid_env mid_heap Hmid.
      autounfold with rh_unfold in *.
      rh_fx_reduce_vc.
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      end.
      repeat (
        first
        [ match goal with
          | H : H.lookup ?k mid_env = _ |- context [H.lookup ?k mid_env] =>
              progress rewrite H
          | Hlookup : H.lookup ?key mid_env = _,
            Hctx : context [H.lookup ?key mid_env] |- _ =>
              match Hctx with
              | Hlookup => fail 1
              | _ => progress rewrite Hlookup in Hctx
              end
          end
        | rh_fx_step_lean_with rh_fx_strings3 ]).
      rh_subject_vc_clean.
      all: close_prefix_vcs.
  - destruct Hall as (Hcontract & Hnopanic & Hnostuck).
    split; [rh_project_from_combined Hcontract | split; [exact Hnopanic | exact Hnostuck]].
Qed.

(**
  [commonPrefixLength_contract] proves result bounds, panic-freedom, and termination for
  [commonPrefixLength].
*)
Theorem commonPrefixLength_contract : subject_goal.
Proof.
  destruct prefix_safety_and_bounds as ((Hbounds_a & Hbounds_b) & Hnopanic & _).
  assert (Hterminates : goal_3).
  - unfold goal_3.
    apply (GoEffectsTotal.terminates_of_tvc_x3 body _ rh_specs
      prefix_invariants prefix_measures prefix_ranks).
    cbn -[GoEffectsTotal.twp Core.normalize64 Words.normalize Z.shiftl Z.shiftr
          Z.land Z.lor Z.lxor Z.ldiff Z.lnot].
    rh_fx_unfold_vc.
    unfold GoEffectsTotal.tfn_vc, GoEffectsTotal.rank_lt,
      GoControlTotal.GoControlTotal.rank_lt in *.
    split; [| exact I].
    split; [reflexivity |].
    intros args values entry_env Hargs Hprep entry_heap Hpre.
    eapply twp_hseq_cut with (mid_inv := prefix_after_min entry_env).
    + autounfold with rh_unfold in *.
      cbn -[Core.normalize64 Words.normalize Z.shiftl Z.shiftr
            Z.land Z.lor Z.lxor Z.ldiff Z.lnot].
      repeat (rh_fx_step_lean_with rh_fx_strings3).
      rh_subject_vc_clean.
      all: close_prefix_vcs.
    + intros mid_env mid_heap Hmid.
      autounfold with rh_unfold in *.
      cbn -[Core.normalize64 Words.normalize Z.shiftl Z.shiftr
            Z.land Z.lor Z.lxor Z.ldiff Z.lnot].
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      end.
      repeat (
        first
        [ match goal with
          | H : H.lookup ?k mid_env = _ |- context [H.lookup ?k mid_env] =>
              progress rewrite H
          | Hlookup : H.lookup ?key mid_env = _,
            Hctx : context [H.lookup ?key mid_env] |- _ =>
              match Hctx with
              | Hlookup => fail 1
              | _ => progress rewrite Hlookup in Hctx
              end
          end
        | rh_fx_step_lean_with rh_fx_strings3 ]).
      rh_subject_vc_clean.
      all: close_prefix_vcs.
  - unfold subject_goal.
    tauto.
Qed.

(**
  [commonPrefixLength_contract_nostuck] proves progress for [commonPrefixLength].
*)
Theorem commonPrefixLength_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 prefix_safety_and_bounds)).
Qed.
