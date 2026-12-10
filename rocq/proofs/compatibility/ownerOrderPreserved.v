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
From RH.Subjects.proofs.compatibility.ownerOrderPreserved
  Require Import ownerOrderPreserved_contract_subject.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [oop_pre] states the entry-heap precondition for [ownerOrderPreserved].

  Takes [args] ([Sem.args]) which binds the slice parameter [currentPlaces].
  Takes [heap] ([Memory.heap]) which holds the entry heap.
*)
Local Definition oop_pre (args : Sem.args) (heap : Memory.heap) : Prop :=
  True /\
  Sem.slice_reg heap args "currentPlaces" /\
  RecordValues.slice_register heap args "currentPlaces".

(**
  [oop_post] combines both functional postconditions of [ownerOrderPreserved].

  Takes [args] ([Sem.args]) which binds the entry arguments.
  Takes [entry_heap] ([Memory.heap]) which holds the entry heap.
  Takes [result] ([Sem.result]) which holds the boolean return value.
  Takes [final_heap] ([Memory.heap]) which holds the exit heap.
*)
Local Definition oop_post
  (args : Sem.args)
  (entry_heap : Memory.heap)
  (result : Sem.result)
  (final_heap : Memory.heap) : Prop :=
  (RSE.length (Sem.hseq entry_heap args "currentPlaces") <= 1 ->
     Sem.result_bool result = true) /\
  (Sem.result_bool result = true ->
     forall position,
       1 <= position < RSE.length (Sem.hseq entry_heap args "currentPlaces") ->
       RSE.index (Sem.hseq entry_heap args "currentPlaces") position >
       RSE.index (Sem.hseq entry_heap args "currentPlaces") (position - 1)).

(**
  [oop_temps] asserts that the three integer temporaries used inside the loop hold
  integer values in the local environment.

  Takes [env] ([E.env]) which maps local names to values.
*)
Local Definition oop_temps (env : E.env) : Prop :=
  (exists value, H.lookup "#t1" env = Some (Memory.Leaf (Core.VInt value))) /\
  (exists value, H.lookup "#t2" env = Some (Memory.Leaf (Core.VInt value))) /\
  (exists value, H.lookup "#t3" env = Some (Memory.Leaf (Core.VInt value))).

(**
  [oop_inv] is the loop invariant at the head of the scan over [currentPlaces].

  Takes [entry_env] ([E.env]) which holds the function-entry locals.
  Takes [entry_heap] ([Memory.heap]) which holds the function-entry heap.
  Takes [env] ([E.env]) which holds the current loop-head locals.
  Takes [heap] ([Memory.heap]) which holds the current heap.
*)
Local Definition oop_inv
  (entry_env : E.env)
  (entry_heap : Memory.heap)
  (env : E.env)
  (heap : Memory.heap) : Prop :=
  exists block offset length capacity index,
    H.lookup "currentPlaces" env =
      Some (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)) /\
    H.lookup "index" env = Some (Memory.Leaf (Core.VInt index)) /\
    Z.of_nat length = RSE.length (Sem.local_hseq entry_heap entry_env "currentPlaces") /\
    (length <= capacity)%nat /\
    Z.of_nat capacity < Core.int64_half /\
    1 <= index <= Z.of_nat length /\
    (forall position,
       0 <= position < Z.of_nat length ->
       nth (offset + Z.to_nat position) (SliceOps.contents heap (Some block)) 0 =
         RSE.index (Sem.local_hseq entry_heap entry_env "currentPlaces") position) /\
    (forall position,
       1 <= position < index ->
       RSE.index (Sem.local_hseq entry_heap entry_env "currentPlaces") position >
         RSE.index (Sem.local_hseq entry_heap entry_env "currentPlaces") (position - 1)) /\
    oop_temps env.

(**
  [oop_invs] attaches [oop_inv] to loop 0 of [ownerOrderPreserved].

  Takes [fn_name] ([string]) which identifies the function.
  Takes [entry_env] ([E.env]) which holds the entry locals.
  Takes [entry_heap] ([Memory.heap]) which holds the entry heap.
*)
Local Definition oop_invs
  (fn_name : string)
  (entry_env : E.env)
  (entry_heap : Memory.heap) : Sem.invariants :=
  if String.eqb fn_name "ownerOrderPreserved" then
    [(Sem.loop_of body "ownerOrderPreserved" 0, oop_inv entry_env entry_heap)]
  else
    [].

(**
  [oop_tinvs] existentially packages [oop_inv] for the termination VC.

  Takes [fn_name] ([string]) which identifies the function.
  Takes [entry_env] ([E.env]) which holds the entry locals.
*)
Local Definition oop_tinvs
  (fn_name : string)
  (entry_env : E.env) : GoEffects.invariants :=
  if String.eqb fn_name "ownerOrderPreserved" then
    [(Sem.loop_of body "ownerOrderPreserved" 0,
      fun env heap => exists entry_heap, oop_inv entry_env entry_heap env heap)]
  else
    [].

(**
  [oop_ranks] assigns termination rank 1 to [ownerOrderPreserved].

  Takes [fn_name] ([string]) which identifies the function.
*)
Local Definition oop_ranks (fn_name : string) : GoEffectsTotal.rank :=
  if String.eqb fn_name "ownerOrderPreserved" then
    GoEffectsTotal.Rank 1 (fun _ _ => 0)
  else
    GoEffectsTotal.no_rank.

(**
  [oop_meas] gives the loop variant [len(currentPlaces) - index].

  Takes [fn_name] ([string]) which identifies the function.
  Takes [entry_env] ([E.env]) which is unused by the state-local variant.
*)
Local Definition oop_meas
  (fn_name : string)
  (entry_env : E.env) : GoEffectsTotal.measures :=
  if String.eqb fn_name "ownerOrderPreserved" then
    [(Sem.loop_of body "ownerOrderPreserved" 0,
      fun env heap =>
        RSE.length (Sem.local_hseq heap env "currentPlaces") -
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
  [sc_own] resolves the [#slice.own] intrinsic in [ownerOrderPreserved].
*)
Local Lemma sc_own :
  SliceOps.slice_call (GoEffects.program body) "#slice.own" = Some SliceOps.Own.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_len] resolves the [#slice.len] intrinsic in [ownerOrderPreserved].
*)
Local Lemma sc_len :
  SliceOps.slice_call (GoEffects.program body) "#slice.len" = Some SliceOps.Len.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_get] resolves the [#slice.get] intrinsic in [ownerOrderPreserved].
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
  [own_places] evaluates [#slice.own] on either a non-nil or nil slice value.

  Takes [gen] ([SliceOps.gen]) which supplies fresh allocation tokens.
  Takes [slice_val] ([Memory.mem_value]) which is the entry slice value.
  Takes [heap] ([Memory.heap]) which is the entry heap.
*)
Local Lemma own_places :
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
      Z.of_nat capacity < Core.int64_half /\
      (forall position,
         0 <= position < Z.of_nat length ->
         nth (offset + Z.to_nat position) (SliceOps.contents heap_after (Some block)) 0 =
           RSE.index (GoSlices.hseq_of heap (Some slice_val)) position).
Proof.
  intros gen slice_val heap
         [(block & offset & length & capacity & Hhdr & Hle & Hlt) | [Hhdr Hnil]].
  - exists block, offset, length, capacity, heap.
    rewrite (rh_slice_own_hdr gen slice_val heap block offset length capacity Hhdr).
    rewrite (rh_hseq_length_hdr heap slice_val block offset length capacity Hhdr).
    split; [reflexivity |].
    split; [reflexivity |].
    split; [exact Hle |].
    split; [exact Hlt |].
    intros position Hpos.
    rewrite (rh_hseq_index_hdr heap slice_val block offset length capacity position Hhdr Hpos).
    reflexivity.
  - subst slice_val.
    exists (List.length heap), 0%nat, 0%nat, 0%nat, (heap ++ [SliceOps.block []])%list.
    rewrite rh_slice_own_nil, rh_hseq_length_nil.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [lia |].
    split; [unfold Core.int64_half; lia |].
    intros position Hpos.
    lia.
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
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr
       Core.eval_bin option_map Nat.leb Nat.eqb
       Memory.value_valid SliceOps.vint H.assign_local andb orb].

(**
  [lcbn] simplifies one step including concrete environment lookups.
*)
Local Ltac lcbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results
       StringOps4.heap_execute StringOps4.write_register
       StringOps4.assign_results StringOps4.assign_local
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr
       Core.eval_bin option_map Nat.leb Nat.eqb
       Memory.value_valid SliceOps.vint H.assign_local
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
  | |- ?G =>
      fail 1 "OOP_STEP_FAIL:" G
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
  [step_oop_prefix] symbolically executes from function entry up to the loop head of
  [ownerOrderPreserved], establishing the initial invariant.
*)
Local Ltac step_oop_prefix Hargs Hprep Hpre entry_heap Hvs Hret_true :=
  let vs := fresh "vs" in
  let Hvm := fresh "Hvm" in
  let Hreg := fresh "Hreg" in
  let Hord := fresh "Hord" in
  let g1 := fresh "g1" in
  let block := fresh "block" in
  let offset := fresh "offset" in
  let length := fresh "length" in
  let capacity := fresh "capacity" in
  let h1 := fresh "h1" in
  let Hlen := fresh "Hlen" in
  let Hle := fresh "Hle" in
  let Hlt := fresh "Hlt" in
  let Hidx := fresh "Hidx" in
  let inner := fresh "inner" in
  let Hvsx := fresh "Hvsx" in
  let Hvx := fresh "Hvx" in
  let Hsh := fresh "Hsh" in
  let Hle1 := fresh "Hle1" in
  cbn [GoEffects.arg_values] in Hargs;
  destruct (H.lookup "currentPlaces" _) as [vs|] eqn:Hvs;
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
  destruct (H.values_match [vs] [Memory.Interface]) eqn:Hvm;
  [| discriminate];
  change ((Memory.typed Memory.Interface vs && true)%bool = true) in Hvm;
  rewrite andb_true_r in Hvm;
  inversion Hprep;
  subst;
  clear Hprep;
  destruct Hpre as [_ [Hreg _]];
  rh_entry_slice;
  assert (Hord :
    (exists block0 offset0 length0 capacity0,
       SliceOps.hdr_opt vs = Some (block0, offset0, length0, capacity0) /\
       (length0 <= capacity0)%nat /\
       Z.of_nat capacity0 < Core.int64_half) \/
    (SliceOps.hdr_opt vs = None /\ vs = Memory.InterfaceValue None))
    by (match goal with
        | Hs : _ \/ _ |- _ =>
            destruct Hs as [(b0 & o0 & l0 & c0 & Hhdr & _ & _ & Hle0 & Hlt0) | [Hhdr Hnil]];
            [left; exists b0, o0, l0, c0; auto | right; auto]
        end);
  lcall sc_own;
  unfold GoEffectsExt.swp5;
  intro g1;
  destruct (own_places g1 vs entry_heap Hord)
    as (block & offset & length & capacity & h1 & Hown & Hlen & Hle & Hlt & Hidx);
  rewrite Hown;
  clear Hown;
  lcbn;
  destruct (EntryHeap.typed_interface_inv vs Hvm) as [inner [Hvsx Hvx]];
  assert (Hsh :
    StringOps4.H.same_shape vs
      (SliceOps.value_of (SliceOps.Hdr (Some block) offset length capacity)) = true)
    by (rewrite Hvsx;
        unfold StringOps4.H.same_shape;
        cbn in Hvx |- *;
        rewrite Hvx;
        reflexivity);
  rewrite Hsh;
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
  destruct (Z.of_nat length <=? 1) eqn:Hle1;
  [ apply Z.leb_le in Hle1; lstep1; Hret_true |];
  apply Z.leb_gt in Hle1;
  lstep1;
  do 4 lstep1;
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
    exists block, offset, length, capacity, 1;
    unfold Sem.local_hseq, Sem.hseq;
    cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
    repeat match goal with
    | |- _ /\ _ => split
    end;
    [ reflexivity
    | reflexivity
    | exact Hlen
    | exact Hle
    | exact Hlt
    | lia
    | lia
    | exact Hidx
    | let pos := fresh "pos" in
      let Hpos := fresh "Hpos" in
      intros pos Hpos; lia
    | unfold oop_temps;
      repeat match goal with
      | |- _ /\ _ => split
      end;
      eexists; reflexivity ]
  |].

(**
  [step_oop_iter] symbolically executes one iteration of the loop in
  [ownerOrderPreserved].
*)
Local Ltac step_oop_iter
  block1 offset1 length1 index heap2 Hplaces Hindex Htemps val_curr val_prev
  Hret_false Hbreak :=
  let Ht1 := fresh "Ht1" in
  let Ht2 := fresh "Ht2" in
  let Ht3 := fresh "Ht3" in
  let Hcmp := fresh "Hcmp" in
  let Hle := fresh "Hle" in
  cbn [E.eval_expr];
  scall sc_len;
  rewrite Hplaces;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  cbn [SliceOps.len];
  unfold SliceOps.vint;
  scbn;
  destruct Htemps as (Ht1 & Ht2 & Ht3);
  rewrite (asgn_i "#t1" (Z.of_nat length1) _ Ht1);
  scbn;
  step1;
  lup;
  rewrite Hindex;
  scbn;
  destruct (index <? Z.of_nat length1) eqn:Hcmp;
  [| apply Z.ltb_ge in Hcmp; step1; Hbreak];
  apply Z.ltb_lt in Hcmp;
  scall sc_get;
  lup;
  rewrite Hplaces, Hindex;
  scbn;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 index) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt index (Z.of_nat length1)) ltac:(lia));
  unfold SliceOps.vint;
  scbn;
  set (val_curr := nth (offset1 + Z.to_nat index) (SliceOps.contents heap2 (Some block1)) 0);
  rewrite (asgn_i "#t2" val_curr) by (lup; exact Ht2);
  scbn;
  scall sc_get;
  lup;
  rewrite Hplaces, Hindex;
  scbn;
  rewrite (Core.normalize64_identity (index - 1))
    by (unfold Core.signed64, Core.int64_half in *; lia);
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite hdr_raw_of;
  unfold SliceOps.in_range;
  cbn [SliceOps.len SliceOps.off SliceOps.blk];
  rewrite (proj2 (Z.leb_le 0 (index - 1)) ltac:(lia));
  rewrite (proj2 (Z.ltb_lt (index - 1) (Z.of_nat length1)) ltac:(lia));
  unfold SliceOps.vint;
  scbn;
  set (val_prev :=
    nth (offset1 + Z.to_nat (index - 1)) (SliceOps.contents heap2 (Some block1)) 0);
  rewrite (asgn_i "#t3" val_prev) by (lup; exact Ht3);
  scbn;
  step1;
  lup;
  scbn;
  destruct (val_curr <=? val_prev) eqn:Hle;
  [ step1; Hret_false |];
  apply Z.leb_gt in Hle;
  step1;
  astep
    ltac:(rewrite Hindex;
          cbn [Core.eval_bin option_map];
          rewrite (Core.normalize64_identity (index + 1))
            by (unfold Core.signed64, Core.int64_half in *; lia);
          reflexivity)
    ltac:(apply asgn_i; lup; exists index; exact Hindex).

(**
  [oop_vc] proves the partial-correctness and panic-freedom VC for
  [ownerOrderPreserved].

  Takes [panic_prop] ([Prop]) which is [True] for functional proofs and [False] for
  panic-freedom.
  Takes [target_post] ([Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop])
  which is implied by [oop_post].
*)
Local Lemma oop_vc :
  forall (panic_prop : Prop)
         (target_post : Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop),
    (forall args entry_heap result final_heap,
       oop_post args entry_heap result final_heap ->
       target_post args entry_heap result final_heap) ->
    GoEffectsExt.program_vc_h
      (GoEffects.program body)
      (EntryHeap.with_entry body oop_pre target_post rh_specs)
      panic_prop true 5 oop_invs (E.functions (GoEffects.program body)).
Proof.
  intros panic_prop target_post Himp.
  cbn [GoEffectsExt.program_vc_h GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsExt.fn_vc_h, oop_invs.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb].
  split; [reflexivity |].
  intros args vals entry_env Hargs Hprep entry_heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let Hvs := fresh "Hvs" in
  step_oop_prefix Hargs Hprep Hpre entry_heap Hvs
    ltac:(cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split; [reflexivity |];
          apply Himp;
          unfold oop_post, Sem.hseq;
          rewrite res_bool, Hvs;
          split; [intros _; reflexivity | intros _ pos Hpos; lia]).
  intros loop_env loop_heap
         (block1 & offset1 & length1 & capacity1 & index &
          Hplaces & Hindex & Hlen1 & Hcap_le1 & Hlt1 & Hrng1 & Hidx1 & Hinv & Htemps) _.
  let val_curr := fresh "val_curr" in
  let val_prev := fresh "val_prev" in
  step_oop_iter block1 offset1 length1 index loop_heap Hplaces Hindex Htemps val_curr val_prev
    ltac:(cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split; [reflexivity |];
          apply Himp;
          unfold oop_post, Sem.hseq;
          rewrite res_bool, Hvs;
          unfold Sem.local_hseq, Sem.hseq in Hlen1;
          cbn [H.lookup String.eqb Ascii.eqb Bool.eqb] in Hlen1;
          split; [intros Hshort; lia | intros Hcontra; discriminate])
    ltac:(cbn [GoEffects.on_break];
          step1;
          cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
               EntryHeap.with_entry GoEffects.entry body Sem.mk_func
               String.eqb Ascii.eqb Bool.eqb];
          split; [reflexivity |];
          apply Himp;
          unfold oop_post, Sem.hseq;
          rewrite res_bool, Hvs;
          unfold Sem.local_hseq, Sem.hseq in Hlen1, Hinv;
          cbn [H.lookup String.eqb Ascii.eqb Bool.eqb] in Hlen1, Hinv;
          split; [intros _; reflexivity |];
          intros _ pos Hpos;
          apply Hinv;
          lia).
  exists block1, offset1, length1, capacity1, (index + 1).
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - lup.
    exact Hplaces.
  - lup.
    reflexivity.
  - exact Hlen1.
  - exact Hcap_le1.
  - exact Hlt1.
  - lia.
  - lia.
  - exact Hidx1.
  - intros pos Hpos.
    destruct (Z.eq_dec pos index) as [-> | Hneq].
    + rewrite <- (Hidx1 index ltac:(lia)).
      rewrite <- (Hidx1 (index - 1) ltac:(lia)).
      fold val_curr val_prev.
      lia.
    + apply Hinv.
      lia.
  - unfold oop_temps.
    repeat match goal with
    | |- _ /\ _ => split
    end;
    lup;
    eexists;
    reflexivity.
Qed.

(**
  [oop_term] certifies termination of [ownerOrderPreserved] via the variant
  [len(currentPlaces) - index].
*)
Local Lemma oop_term : goal_3.
Proof.
  unfold goal_3.
  apply (GoEffectsTotal.terminates_from_heap_of_tvc
           body _ rh_specs oop_tinvs oop_meas oop_ranks).
  cbn [GoEffectsTotal.tprogram_vc GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsTotal.tfn_vc, oop_tinvs, oop_meas, oop_ranks.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb
       GoEffectsTotal.rank_level GoEffectsTotal.rank_measure].
  split; [reflexivity |].
  intros args vals entry_env Hargs Hprep entry_heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let Hvs := fresh "Hvs" in
  step_oop_prefix Hargs Hprep Hpre entry_heap Hvs ltac:(exact I).
  intros loop_env loop_heap
         (entry_heap0 & block1 & offset1 & length1 & capacity1 & index &
          Hplaces & Hindex & Hlen1 & Hcap_le1 & Hlt1 & Hrng1 & Hidx1 & Hinv & Htemps) _.
  split.
  - unfold Sem.local_hseq, Sem.hseq.
    rewrite Hplaces.
    rewrite (rh_hseq_length_hdr _ _ block1 offset1 length1 capacity1
               (hdr_opt_of block1 offset1 length1 capacity1 Hcap_le1 Hlt1)).
    rewrite (lint_v _ _ _ Hindex).
    lia.
  - let val_curr := fresh "val_curr" in
    let val_prev := fresh "val_prev" in
    step_oop_iter block1 offset1 length1 index loop_heap Hplaces Hindex Htemps
      val_curr val_prev
      ltac:(exact I)
      ltac:(cbn [GoEffects.on_break]; step1; exact I).
    split.
    + exists entry_heap0, block1, offset1, length1, capacity1, (index + 1).
      repeat match goal with
      | |- _ /\ _ => split
      end.
      * lup.
        exact Hplaces.
      * lup.
        reflexivity.
      * exact Hlen1.
      * exact Hcap_le1.
      * exact Hlt1.
      * lia.
      * lia.
      * exact Hidx1.
      * intros pos Hpos.
        destruct (Z.eq_dec pos index) as [-> | Hneq].
        -- rewrite <- (Hidx1 index ltac:(lia)).
           rewrite <- (Hidx1 (index - 1) ltac:(lia)).
           fold val_curr val_prev.
           lia.
        -- apply Hinv.
           lia.
      * unfold oop_temps.
        repeat match goal with
        | |- _ /\ _ => split
        end;
        lup;
        eexists;
        reflexivity.
    + unfold Sem.local_hseq, Sem.hseq.
      rewrite (lint_v _ "index" (index + 1)) by (lup; reflexivity).
      rewrite (lint_v _ "index" index Hindex).
      lup.
      rewrite Hplaces.
      rewrite (rh_hseq_length_hdr _ _ block1 offset1 length1 capacity1
                 (hdr_opt_of block1 offset1 length1 capacity1 Hcap_le1 Hlt1)).
      lia.
Qed.

(**
  [oop_both] bundles the two functional contracts and progress via
  [EntryHeap.contract_nostuck].
*)
Local Lemma oop_both : (goal_0 /\ goal_1) /\ nostuck_goal.
Proof.
  destruct (EntryHeap.contract_nostuck
              body oop_pre oop_post rh_specs oop_invs body_wf
              (oop_vc True oop_post (fun _ _ _ _ H => H))) as [Hholds Hnostuck].
  split; [| exact Hnostuck].
  split.
  - intros args entry_heap result final_heap Hpre Hret.
    exact (proj1 (Hholds args entry_heap result final_heap Hpre Hret)).
  - intros args entry_heap result final_heap Hpre Hret.
    exact (proj2 (Hholds args entry_heap result final_heap Hpre Hret)).
Qed.

(**
  [ownerOrderPreserved_contract] certifies the functional postconditions, panic-freedom,
  and termination of [ownerOrderPreserved].
*)
Theorem ownerOrderPreserved_contract : subject_goal.
Proof.
  destruct oop_both as [[Hgoal0 Hgoal1] _].
  unfold subject_goal.
  split; [exact Hgoal0 |].
  split; [exact Hgoal1 |].
  split; [exact (EntryHeap.nopanic_of_vc
                   body oop_pre rh_specs oop_invs true
                   (oop_vc False _ (fun _ _ _ _ _ => I))) |].
  exact oop_term.
Qed.

(**
  [ownerOrderPreserved_contract_nostuck] certifies progress for [ownerOrderPreserved].
*)
Theorem ownerOrderPreserved_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 oop_both).
Qed.
