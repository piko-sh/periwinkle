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
From Proofs.proofs.lib Require Import EntryHeapAll EntryHeapNorm.
Import ListNotations.
Open Scope Z_scope.

(**
  [wp_hseq_step] decomposes a sequential composition [E.HSeq stmt1 stmt2] into a
  weakest precondition for [stmt1] whose normal postcondition continues with [stmt2].

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level.
  Takes [loop_invs] which supplies loop invariants.
  Takes [stmt1] and [stmt2] which are the first and second statements.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
*)
Lemma wp_hseq_step
  program specs panic_prop strict level loop_invs
  stmt1 stmt2 normal_post return_post locals heap :
  GoEffectsExt.wp program specs panic_prop strict level loop_invs stmt1
    (GoEffects.Posts
       (GoEffectsExt.wp program specs panic_prop strict level loop_invs
          stmt2 normal_post return_post)
       (GoEffects.on_break normal_post)
       (GoEffects.on_continue normal_post))
    return_post locals heap ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    (E.HSeq stmt1 stmt2) normal_post return_post locals heap.
Proof. exact (fun H => H). Qed.

(**
  [wp_hskip_single] discharges a single [E.HSkip] statement from its normal
  postcondition.

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level.
  Takes [loop_invs] which supplies loop invariants.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
*)
Lemma wp_hskip_single
  program specs panic_prop strict level loop_invs
  normal_post return_post locals heap :
  GoEffects.on_normal normal_post locals heap ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    E.HSkip normal_post return_post locals heap.
Proof. exact (fun H => H). Qed.

(**
  [wp_hassign_single] steps a single [E.HAssign] statement at level 4 or above by
  evaluating [rhs] and assigning the result to [target_name].

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level (at least 4).
  Takes [loop_invs] which supplies loop invariants.
  Takes [target_name] which is the destination local register.
  Takes [rhs] which is the right-hand side expression.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [value] which is the evaluated expression value.
  Takes [next_locals] which is the updated local environment.
*)
Lemma wp_hassign_single
  program specs panic_prop strict level loop_invs
  target_name rhs normal_post return_post
  locals heap value next_locals :
  Nat.leb 4 level = true ->
  H.eval_expr (E.lower_expr program locals rhs) locals = Some value ->
  StringOps4.assign_local target_name value locals = Some next_locals ->
  GoEffects.on_normal normal_post next_locals heap ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    (E.HAssign target_name rhs) normal_post return_post locals heap.
Proof.
  intros Hlevel Heval Hassign Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec.
  rewrite Hlevel.
  cbn [StringOps4.heap_execute].
  rewrite Heval.
  unfold StringOps4.write_register.
  rewrite Hassign.
  exact Hpost.
Qed.

(**
  [wp_hnumeric_single] steps a single [E.HNumeric] statement by evaluating its operands,
  applying [op], and writing the result into [target_name].

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level.
  Takes [loop_invs] which supplies loop invariants.
  Takes [target_name] which is the destination local register.
  Takes [op] which is the numeric opcode.
  Takes [args] which are the operand expressions.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [vals] which are the evaluated operand values.
  Takes [result] which is the numeric operation result.
  Takes [next_locals] which is the updated local environment.
*)
Lemma wp_hnumeric_single
  program specs panic_prop strict level loop_invs
  target_name op args normal_post return_post
  locals heap vals result next_locals :
  E.eval_values program args locals = Some vals ->
  Numeric.eval op vals = Numeric.Result result ->
  H.assign_local target_name result locals = Some next_locals ->
  GoEffects.on_normal normal_post next_locals heap ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    (E.HNumeric target_name op args) normal_post return_post locals heap.
Proof.
  intros Heval Hnum Hassign Hpost.
  cbn [GoEffectsExt.wp].
  rewrite Heval, Hnum, Hassign.
  exact Hpost.
Qed.

(**
  [wp_hif_single] steps a single [E.HIf] branch by evaluating [cond] to Boolean [flag]
  and delegating to the selected branch.

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level.
  Takes [loop_invs] which supplies loop invariants.
  Takes [cond] which is the branch condition expression.
  Takes [then_stmt] and [else_stmt] which are the true and false branches.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [flag] which is the evaluated Boolean condition value.
*)
Lemma wp_hif_single
  program specs panic_prop strict level loop_invs
  cond then_stmt else_stmt normal_post return_post
  locals heap flag :
  E.eval_expr program cond locals = Some (Memory.Leaf (Core.VBool flag)) ->
  (if flag
   then GoEffectsExt.wp program specs panic_prop strict level loop_invs
          then_stmt normal_post return_post locals heap
   else GoEffectsExt.wp program specs panic_prop strict level loop_invs
          else_stmt normal_post return_post locals heap) ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    (E.HIf cond then_stmt else_stmt) normal_post return_post locals heap.
Proof.
  intros Hcond Hbranch.
  cbn [GoEffectsExt.wp].
  rewrite Hcond.
  exact Hbranch.
Qed.

(**
  [wp_hreturn_single] discharges a single [E.HReturn] statement by evaluating the return
  expressions and proving [return_post].

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level.
  Takes [loop_invs] which supplies loop invariants.
  Takes [results] which are the return expressions.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [values] which are the evaluated return values.
*)
Lemma wp_hreturn_single
  program specs panic_prop strict level loop_invs
  results normal_post return_post locals heap values :
  E.eval_values program results locals = Some values ->
  return_post values heap ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    (E.HReturn results) normal_post return_post locals heap.
Proof.
  intros Heval Hret.
  cbn [GoEffectsExt.wp].
  rewrite Heval.
  exact Hret.
Qed.

(**
  [wp_hcall_slice_single] steps a single level-5 [SliceOps] call by evaluating its
  arguments, dispatching on every growth oracle [growth], and assigning results.

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [loop_invs] which supplies loop invariants.
  Takes [dst] which lists the destination result registers.
  Takes [callee_id] which identifies the slice intrinsic.
  Takes [args] which are the call argument expressions.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [op] which is the resolved slice operation.
  Takes [vals] which are the evaluated argument values.
*)
Lemma wp_hcall_slice_single
  program specs panic_prop strict loop_invs
  dst callee_id args normal_post return_post
  locals heap op vals :
  SliceOps.slice_call program callee_id = Some op ->
  E.eval_values program args locals = Some vals ->
  (forall growth,
    match SliceOps.eval growth op vals heap with
    | SliceOps.Values rs next_heap =>
        match StringOps4.assign_results dst rs locals with
        | Some next_locals => GoEffects.on_normal normal_post next_locals next_heap
        | None             => False
        end
    | SliceOps.Panic _ => panic_prop
    | SliceOps.Ill     => False
    end) ->
  GoEffectsExt.wp program specs panic_prop strict 5 loop_invs
    (E.HCall dst callee_id args) normal_post return_post locals heap.
Proof.
  intros Hop Hvals Hbody.
  cbn [GoEffectsExt.wp].
  rewrite Hop, Hvals.
  unfold GoEffectsExt.swp5.
  intro growth.
  specialize (Hbody growth).
  destruct (SliceOps.eval growth op vals heap) as [rs next_heap | payload |];
    [| exact Hbody | contradiction].
  unfold GoEffectsExt.w_results.
  cbn [Nat.leb].
  destruct (StringOps4.assign_results dst rs locals);
    [exact Hbody | contradiction].
Qed.

(**
  [same_shape_interface] proves that any two well-typed interface values have the same
  reassignment shape.

  Takes [val1] and [val2] which are two interface-typed memory values.
*)
Lemma same_shape_interface val1 val2 :
  Memory.typed Memory.Interface val1 = true ->
  Memory.typed Memory.Interface val2 = true ->
  StringOps4.H.same_shape val1 val2 = true.
Proof.
  intros Hty1 Hty2.
  destruct (EntryHeap.typed_interface_inv _ Hty1) as [inner1 [-> Hvalid1]].
  destruct (EntryHeap.typed_interface_inv _ Hty2) as [inner2 [-> Hvalid2]].
  cbn in Hvalid1, Hvalid2 |- *.
  rewrite Hvalid1, Hvalid2.
  reflexivity.
Qed.

(**
  [same_shape_word] proves that any two well-typed word values of the same word kind
  [kind] have the same reassignment shape.

  Takes [kind] which is the common word width and signedness kind.
  Takes [val1] and [val2] which are two word-typed memory values.
*)
Lemma same_shape_word kind val1 val2 :
  Memory.typed (Memory.Word kind) val1 = true ->
  Memory.typed (Memory.Word kind) val2 = true ->
  StringOps4.H.same_shape val1 val2 = true.
Proof.
  intros Hty1 Hty2.
  destruct (EntryHeap.typed_word_inv _ _ Hty1) as [word1 [-> Hvalid1]].
  destruct (EntryHeap.typed_word_inv _ _ Hty2) as [word2 [-> Hvalid2]].
  unfold StringOps4.H.same_shape, Words.value_validb.
  cbn.
  rewrite (proj2 (Words.kind_eqb_true_iff kind kind) eq_refl).
  rewrite Hvalid1, Hvalid2.
  reflexivity.
Qed.

(**
  [assign_results_one] lifts a single local assignment into [StringOps4.assign_results]
  for a 1-element result list.

  Takes [target_name] which is the destination register name.
  Takes [value] which is the assigned value.
  Takes [locals] and [next_locals] which are the pre- and post-assignment environments.
*)
Lemma assign_results_one target_name value locals next_locals :
  StringOps4.assign_local target_name value locals = Some next_locals ->
  StringOps4.assign_results [target_name] [value] locals = Some next_locals.
Proof.
  intros Hassign.
  cbn [StringOps4.assign_results].
  rewrite Hassign.
  reflexivity.
Qed.

(**
  [valid_of_typed_interface] extracts [Memory.value_valid] from an interface typing
  hypothesis.

  Takes [value] which is an interface-typed memory value.
*)
Lemma valid_of_typed_interface value :
  Memory.typed Memory.Interface value = true ->
  Memory.value_valid value = true.
Proof.
  intros Htyped.
  destruct (EntryHeap.typed_interface_inv _ Htyped) as [inner [-> Hvalid]].
  exact Hvalid.
Qed.

(**
  [rh_valid_close] closes scalar, word, interface, and [same_shape] validity side
  conditions generated during symbolic stepping.
*)
Ltac rh_valid_close :=
  try match goal with
  | |- true = _ => symmetry
  end;
  repeat match goal with
  | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
  end;
  try reflexivity;
  try assumption;
  try (eapply valid_of_typed_interface; assumption);
  try apply SliceOps.value_of_valid;
  try apply SliceOps.frozen_valid;
  try apply SliceOps.value_of_typed;
  try apply SliceOps.frozen_typed;
  try apply GoEffectsExt.value_valid_word_normalize_ext;
  try apply GoEffectsExt.value_valid_bool_ext;
  try apply GoEffectsExt.value_valid_scalar64_ext;
  try apply GoEffectsExt.value_validb_normalize_ext;
  try (apply SliceOps.cword_valid;
       first [reflexivity | apply GoEffectsExt.value_validb_normalize_ext]);
  try (rh_step_bounds;
       apply GoEffectsExt.scalar_valid_int64_ext;
       unfold Core.int64_half in *;
       lia);
  try (rh_step_bounds;
       apply Words.value_validb_true_iff;
       unfold Words.in_range, Words.lower_bound, Words.upper_bound;
       cbn [Words.value_kind Words.value_integer];
       unfold Words.uint32_modulus, Words.uint64_modulus, Core.int64_half in *;
       lia);
  try (apply same_shape_interface;
       first [ assumption
             | reflexivity
             | apply SliceOps.value_of_typed
             | apply SliceOps.frozen_typed ]);
  try (apply same_shape_word; assumption).

(**
  [rh_values_match_close] discharges [H.values_match] typing obligations by splitting
  across parameter lists and closing each element with [rh_valid_close].
*)
Ltac rh_values_match_close :=
  repeat match goal with
  | |- H.values_match (?v :: ?vs) (?t :: ?ts) = true =>
      change ((Memory.typed t v && H.values_match vs ts)%bool = true);
      apply Bool.andb_true_iff;
      split
  | |- H.values_match [] [] = true => reflexivity
  end;
  cbn [Memory.typed Words.typed Words.kind_eqb Words.value_kind
       Words.value_integer andb];
  repeat rewrite ?GoEffectsExt.value_validb_normalize_ext;
  rh_valid_close.

(**
  [rh_open_entry_fn] unfolds a level-5 [GoEffectsExt.fn_vc_h] verification condition,
  unpacks argument lookups and parameter typing, and exposes the entry precondition.

  Takes [body] which is the lowered function bundle definition.
  Takes [entry_prog] which is the entry program definition.
*)
Ltac rh_open_entry_fn body entry_prog :=
  unfold GoEffectsExt.fn_vc_h, EntryHeap.with_entry;
  unfold body, GoSlices.mk_func;
  cbn [E.parameters E.function_results E.body E.result_slots
       GoEffects.entry GoEffects.spec_pre];
  repeat match goal with
  | |- context [String.eqb ?s1 ?s2] =>
      let r := eval vm_compute in (String.eqb s1 s2) in
      replace (String.eqb s1 s2) with r by (vm_compute; reflexivity)
  end;
  cbn [GoEffects.spec_pre];
  split; [reflexivity |];
  intros args vals rho0 Hargs Hprep heap Hpre;
  cbn [GoEffects.spec_pre] in Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  repeat match type of Hargs with
  | context [H.lookup ?k args] =>
      let v := fresh "arg" in
      let Hlu := fresh "Hlu" in
      destruct (H.lookup k args) as [v |] eqn:Hlu;
      [cbn [option_map] in Hargs | discriminate Hargs]
  end;
  injection Hargs as <-;
  unfold E.prepare_function, body, GoSlices.mk_func, entry_prog in Hprep;
  cbn [GoEffects.program E.functions H.lookup String.eqb Ascii.eqb Bool.eqb] in Hprep;
  match type of Hprep with
  | context [E.function_metadata_valid ?p ?f] =>
      replace (E.function_metadata_valid p f) with true in Hprep
        by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  change (H.values_match [] []) with true in Hprep;
  cbn -[H.values_match] in Hprep;
  let Hvm := fresh "Hvm" in
  match type of Hprep with
  | context [H.values_match ?vs ?ts] =>
      destruct (H.values_match vs ts) eqn:Hvm; [| discriminate Hprep]
  end;
  cbn [H.values_match] in Hprep;
  inversion Hprep;
  subst;
  clear Hprep;
  repeat match goal with
  | Hm : H.values_match (?v :: ?vs) (?t :: ?ts) = true |- _ =>
      change ((Memory.typed t v && H.values_match vs ts)%bool = true) in Hm;
      apply Bool.andb_true_iff in Hm;
      let Ht := fresh "Hty" in
      destruct Hm as [Ht Hm]
  end;
  unfold Core.int64_half in *;
  repeat match goal with
  | Ht : Memory.typed (Memory.Scalar Core.TInt) ?v = true |- _ =>
      is_var v;
      let z := fresh "z" in
      let Hv := fresh "Hval" in
      destruct (EntryHeap.typed_int_inv v Ht) as [z [-> Hv]];
      clear Ht;
      unfold Memory.scalar_valid in Hv;
      rh_bool_to_prop
  | Ht : Memory.typed (Memory.Scalar Core.TBool) ?v = true |- _ =>
      is_var v;
      let b := fresh "b" in
      destruct (EntryHeap.typed_bool_inv v Ht) as [b ->];
      clear Ht
  | Ht : Memory.typed (Memory.Word ?k) ?v = true |- _ =>
      is_var v;
      let w := fresh "w" in
      let Hv := fresh "Hval" in
      destruct (EntryHeap.typed_word_inv k v Ht) as [w [-> Hv]];
      clear Ht;
      apply Words.validb_true_iff in Hv;
      unfold Words.in_range, Words.lower_bound, Words.upper_bound,
             Words.uint32_modulus, Words.uint64_modulus in Hv;
      cbn in Hv
  end;
  unfold Core.int64_half in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end;
  unfold GoSlices.int, GoSlices.bool, GoSlices.hseq, GoSlices.vseq,
         GoEffects.int, GoEffects.bool in *;
  repeat match goal with
  | Hlu : H.lookup ?k ?a = Some ?v, Hp : context [H.lookup ?k ?a] |- _ =>
      rewrite Hlu in Hp;
      cbn [GoEffects.int_of GoEffects.bool_of Words.value_integer] in Hp
  end.

(**
  [rh_split_slice_reg] splits every [GoSlices.slice_reg] hypothesis into either a
  backing block header with capacity and element bounds or a nil slice.
*)
Ltac rh_split_slice_reg :=
  repeat match goal with
  | Hlu : H.lookup ?name ?a = Some ?v, Hreg : GoSlices.slice_reg ?h ?a ?name |- _ =>
      let Hinv := fresh "Hsr" in
      pose proof (rh_entry_slice_reg_inv h a name v Hlu Hreg) as Hinv;
      clear Hreg;
      let b := fresh "b" in
      let o := fresh "o" in
      let l := fresh "l" in
      let c := fresh "c" in
      let Hhdr := fresh "Hhdr" in
      let Hcap := fresh "Hcap" in
      let Hints := fresh "Hints" in
      let Hle := fresh "Hle" in
      let Hlt := fresh "Hlt" in
      destruct Hinv as [(b & o & l & c & Hhdr & Hcap & Hints & Hle & Hlt) | [Hhdr ->]]
  end;
  unfold Core.int64_half in *;
  repeat match goal with
  | Hlu : H.lookup ?name ?a = Some ?v,
    Hhdr : SliceOps.hdr_opt ?v = Some (?b, _, _, _),
    Hin : GoSlices.slice_in ?h ?a ?name ?lo ?hi |- _ =>
      unfold GoSlices.slice_in, SliceOps.hin in Hin;
      rewrite Hlu, Hhdr in Hin
  end;
  rh_entry_slice;
  rh_slice_bounds.

(**
  [rh_step_prune] attempts to close an unreachable branch by deriving a contradiction
  from slice bounds, reflected Booleans, word normalisation, and [lia].
*)
Ltac rh_step_prune :=
  try solve
  [ exfalso;
    unfold SliceOps.in_range, Core.int64_half,
           Words.uint32_modulus, Words.uint64_modulus in *;
    rh_slice_bounds;
    rh_bool_full;
    rh_step_bounds;
    rewrite ?Nat.leb_le, ?Nat.leb_gt in *;
    try rh_word_normalize;
    lia ].

(**
  [rh_step_eval] simplifies expression evaluation subgoals produced by stepping
  statements and discharges embedded validity checks.
*)
Ltac rh_step_eval :=
  cbn [E.lower_expr E.eval_values E.eval_expr H.eval_expr H.lookup String.eqb Ascii.eqb
       Bool.eqb Core.eval_bin E.eval_word_bin Words.typed Words.value_eqb Words.kind_eqb
       Words.value_kind Words.value_integer Words.of_Z option_map];
  rewrite ?SliceOps.cword_kind;
  repeat match goal with
  | |- context [Words.value_validb ?v] =>
      replace (Words.value_validb v) with true by rh_valid_close
  | |- context [Memory.scalar_valid ?k ?z] =>
      replace (Memory.scalar_valid k z) with true by rh_valid_close
  end;
  cbn [Words.kind_eqb andb orb option_map];
  reflexivity.

(**
  [rh_step_assign_local] discharges [StringOps4.assign_local] and [H.assign_local]
  subgoals by simplifying register updates and closing validity and shape checks.
*)
Ltac rh_step_assign_local :=
  unfold StringOps4.assign_local, H.assign_local;
  cbn [H.lookup H.update String.eqb Ascii.eqb Bool.eqb Memory.value_valid
       Words.of_Z Words.value_kind Words.value_integer Words.kind_eqb
       Words.value_validb Memory.scalar_valid StringOps4.H.same_shape
       StringOps4.reassignable];
  rewrite ?SliceOps.cword_kind;
  repeat match goal with
  | |- context [Memory.value_valid ?v] =>
      replace (Memory.value_valid v) with true by rh_valid_close
  | |- context [StringOps4.H.same_shape ?v1 ?v2] =>
      replace (StringOps4.H.same_shape v1 v2) with true by rh_valid_close
  | |- context [Words.value_validb ?v] =>
      replace (Words.value_validb v) with true by rh_valid_close
  | |- context [Memory.scalar_valid ?k ?z] =>
      replace (Memory.scalar_valid k z) with true by rh_valid_close
  end;
  cbn [orb andb];
  reflexivity.

(**
  [rh_step_numeric_eval] evaluates a [Numeric.eval] subgoal, discharging word validity
  and stripping in-range integer normalisations.
*)
Ltac rh_step_numeric_eval :=
  unfold Numeric.eval, Numeric.lift_word, Numeric.integer, Numeric.converted,
    Operations.eval_binary, Operations.eval_unary, Operations.shift, Operations.compare,
    Operations.compatible, Words.of_Z, Words.kind_eqb;
  cbn -[Words.value_validb Memory.scalar_valid Words.normalize Core.normalize64
        SliceOps.cword SliceOps.contents SliceOps.vcontents SliceOps.elements
        SliceOps.segment SliceOps.decode_le SliceOps.decode_endian
        Z.shiftl Z.shiftr Z.land Z.lor Z.lxor Z.ldiff Z.lnot];
  rewrite ?SliceOps.cword_kind, ?GoEffectsExt.value_validb_normalize_ext;
  repeat match goal with
  | |- context [Words.value_validb ?v] =>
      replace (Words.value_validb v) with true by rh_valid_close
  | |- context [Memory.scalar_valid ?k ?z] =>
      replace (Memory.scalar_valid k z) with true by rh_valid_close
  end;
  cbn -[Words.normalize Core.normalize64 SliceOps.cword SliceOps.contents
        SliceOps.vcontents SliceOps.elements SliceOps.segment SliceOps.decode_le
        SliceOps.decode_endian Z.shiftl Z.shiftr Z.land Z.lor Z.lxor Z.ldiff Z.lnot];
  rh_norm_goal;
  reflexivity.

(**
  [rh_step_one] symbolically advances a [GoEffectsExt.wp] goal across one sequence,
  skip, assignment, numeric op, branch, return, or level-5 slice call.
*)
Ltac rh_step_one :=
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq _ _) _ _ _ _ =>
      apply wp_hseq_step
  | |- GoEffectsExt.wp _ _ _ _ _ _ E.HSkip _ _ _ _ =>
      apply wp_hskip_single;
      cbn [GoEffects.on_normal]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HAssign _ _) _ _ _ _ =>
      eapply wp_hassign_single;
      [ reflexivity
      | rh_step_eval
      | rh_step_assign_local
      | cbn [GoEffects.on_normal] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HNumeric _ _ _) _ _ _ _ =>
      eapply wp_hnumeric_single;
      [ rh_step_eval
      | rh_step_numeric_eval
      | rh_step_assign_local
      | cbn [GoEffects.on_normal] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HIf _ _ _) _ _ _ _ =>
      eapply wp_hif_single;
      [ rh_step_eval
      | match goal with
        | |- (if ?c then _ else _) =>
            let Hb := fresh "Hcond" in
            destruct c eqn:Hb;
            rh_step_prune
        end ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HReturn _) _ _ _ _ =>
      eapply wp_hreturn_single;
      [ rh_step_eval
      | cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
             EntryHeap.with_entry] ]
  | |- GoEffectsExt.wp _ _ _ _ 5 _ (E.HCall _ _ _) _ _ _ _ =>
      eapply wp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | rh_step_eval
      | intro;
        repeat match goal with
        | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- context [SliceOps.hdr_opt ?v] =>
            rewrite H
        | |- context [SliceOps.hdr_raw
                        (SliceOps.value_of (SliceOps.Hdr (Some ?b) ?o ?l ?c))] =>
            change (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b) o l c)))
              with (SliceOps.Hdr (Some b) o l c)
        | |- context [SliceOps.hdr_raw (Memory.InterfaceValue None)] =>
            change (SliceOps.hdr_raw (Memory.InterfaceValue None)) with SliceOps.nil_hdr
        | |- context [SliceOps.conform (Memory.Leaf (Core.VBool ?b)) ?w] =>
            rewrite (SliceOps.conform_bool_eq b w)
        | |- context [SliceOps.conform (Memory.WordValue ?k) ?w] =>
            rewrite (SliceOps.conform_word_eq k w)
        | _ =>
            progress cbn [SliceOps.eval SliceOps.veval SliceOps.hdr_raw SliceOps.hdr_opt
                          SliceOps.len SliceOps.cap SliceOps.off SliceOps.blk
                          SliceOps.elements SliceOps.in_range SliceOps.reslice
                          SliceOps.endian_size SliceOps.endian_word_kind SliceOps.vint
                          SliceOps.arg_len SliceOps.arg_backing SliceOps.vargs
                          Words.of_Z Memory.zero]
        | |- context [if ?c then _ else _] =>
            let Hb := fresh "Hchk" in
            destruct c eqn:Hb;
            try match goal with
            | |- match SliceOps.Panic _ with _ => _ end => change False
            end;
            rh_step_prune
        end;
        rh_norm_goal;
        try (erewrite assign_results_one by rh_step_assign_local);
        cbn [GoEffects.on_normal] ]
  end.
