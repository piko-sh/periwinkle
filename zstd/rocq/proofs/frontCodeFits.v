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
From RH.Subjects.proofs.frontCodeFits Require Import frontCodeFits_contract_subject.
Import ListNotations.
Open Scope string_scope. Open Scope Z_scope.

(**
  [typed_int_inv] extracts the signed 64-bit integer value and range from a value
  accepted by [Memory.typed (Memory.Scalar Core.TInt)].

  Takes [value] ([Memory.value]) which is the typed memory value.
*)
Local Lemma typed_int_inv : forall value,
  Memory.typed (Memory.Scalar Core.TInt) value = true ->
  exists z,
    value = Memory.Leaf (Core.VInt z) /\
    (- Core.int64_half <= z < Core.int64_half).
Proof.
  intros value Htyped.
  destruct value; cbn [Memory.typed] in Htyped; try discriminate.
  match type of Htyped with
  | Memory.scalar_valid _ ?scalar_val = true =>
      destruct scalar_val; cbn in Htyped; try discriminate;
      apply Bool.andb_true_iff in Htyped as [Hlow Hhigh];
      apply Z.leb_le in Hlow;
      apply Z.ltb_lt in Hhigh;
      eexists;
      split; [reflexivity | exact (conj Hlow Hhigh)]
  end.
Qed.

(**
  [open_front_fn] unfolds the [GoEffects] verification condition for [frontCodeFits],
  extracts typed integer arguments, steps the lowered body, and discharges the resulting
  arithmetic goals.
*)
Local Ltac open_front_fn :=
  cbn [GoEffects.program_vc body exported_entry GoEffects.program
       exported_program E.functions];
  split; [| exact I];
  unfold GoEffects.fn_vc, GoEffects.with_entry;
  unfold body;
  cbn [exported_entry E.parameters E.function_results E.body E.result_slots
       GoEffects.entry GoEffects.spec_pre String.eqb Ascii.eqb Bool.eqb];
  rewrite ?String.eqb_refl;
  cbn [GoEffects.spec_pre];
  split; [reflexivity |];
  intros args vals entry_env Hargs Hprep heap Hpre;
  cbn [GoEffects.spec_pre] in Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  repeat match type of Hargs with
  | context [H.lookup ?name args] =>
      let arg_val := fresh "arg" in
      let Hlookup := fresh "Hlookup" in
      destruct (H.lookup name args) as [arg_val |] eqn:Hlookup;
        [cbn [option_map] in Hargs | discriminate Hargs]
  end;
  injection Hargs as <-;
  unfold E.prepare_function, body, exported_program in Hprep;
  cbn [exported_entry GoEffects.program E.functions H.lookup
       String.eqb Ascii.eqb Bool.eqb] in Hprep;
  match type of Hprep with context [E.function_metadata_valid ?prog ?fn] =>
    replace (E.function_metadata_valid prog fn) with true in Hprep
      by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  change (H.values_match [] []) with true in Hprep;
  cbn -[H.values_match] in Hprep;
  let Hvalues_match := fresh "Hvalues_match" in
  match type of Hprep with context [H.values_match ?vs ?ts] =>
    destruct (H.values_match vs ts) eqn:Hvalues_match; [| discriminate Hprep]
  end;
  cbn [H.values_match] in Hprep;
  inversion Hprep;
  subst;
  clear Hprep;
  cbn [H.values_match] in Hvalues_match;
  repeat match type of Hvalues_match with (?lhs && ?rhs)%bool = true =>
    let Htyped := fresh "Htyped" in
    apply Bool.andb_true_iff in Hvalues_match;
    destruct Hvalues_match as [Htyped Hvalues_match]
  end;
  repeat match goal with
  | Htyped : Memory.typed (Memory.Scalar Core.TInt) ?val = true |- _ =>
      is_var val;
      let z := fresh "z" in
      let Hvalue := fresh "Hvalue" in
      destruct (typed_int_inv val Htyped) as [z [-> Hvalue]];
      clear Htyped
  end;
  repeat match goal with
  | Hlookup : H.lookup ?name args = Some _ |- _ =>
      cbn [Sem.int GoEffects.int] in *;
      rewrite ?Hlookup in *
  end;
  cbn [GoEffects.int_of] in *;
  repeat match goal with Hpair : _ /\ _ |- _ => destruct Hpair end;
  unfold Core.int64_half in *;
  cbn -[Core.normalize64 Words.normalize];
  rh_fx_unfold_vc;
  autounfold with rh_unfold in *;
  cbn -[Core.normalize64 Words.normalize];
  repeat (rh_fx_step_with rh_fx_never);
  try exact I;
  try reflexivity;
  try discriminate;
  rh_bool_to_prop;
  try rh_word_normalize;
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ -> _ => intro
  | |- _ <-> _ => split; intro
  | Hpair : _ /\ _ |- _ => destruct Hpair
  | Hbranch : _ \/ _ |- _ => destruct Hbranch
  end;
  try rh_word_normalize;
  try discriminate;
  try congruence;
  lia.

(**
  [frontCodeFits_contract] proves the front-coding size check and panic-freedom
  contract for [frontCodeFits].
*)
Theorem frontCodeFits_contract : subject_goal.
Proof.
  assert (Hall : (goal_0 /\ goal_1) /\ goal_2); [split | unfold subject_goal; tauto].
  - rh_subject_combine.
    apply (GoEffects.triple_of_vc _ _ _ rh_specs rh_invariants).
    open_front_fn.
  - unfold goal_2, Sem.never_panics.
    apply (GoEffects.nopanic_of_vc body _ rh_specs rh_invariants).
    open_front_fn.
Qed.

(**
  [frontCodeFits_contract_nostuck] proves progress for [frontCodeFits] on all inputs.
*)
Theorem frontCodeFits_contract_nostuck : nostuck_goal.
Proof.
  unfold nostuck_goal, Sem.never_stuck.
  apply (GoEffects.nostuck_of_vc body _ (fun _ _ => True) True rh_specs rh_invariants);
    [vm_compute; reflexivity | open_front_fn].
Qed.
