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

From Stdlib Require Import ZArith String Bool Lia.
From RocqHopper.RH Require Import ApiV2.
From RH.Subjects.proofs.schema.componentPriorityBefore
  Require Import componentPriorityBefore_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [u32_valid] proves that any integer in [[0, 2^32)] satisfies [Words.validb] for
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
  [u32_valid_inv] extracts the integer range from [Words.validb Words.Uint32].

  Takes [value] ([Z]) which is a validated 32-bit unsigned integer.
*)
Local Lemma u32_valid_inv :
  forall value,
    Words.validb Words.Uint32 value = true ->
    0 <= value < 4294967296.
Proof.
  intros value Hval.
  unfold Words.validb, Words.lower_bound, Words.upper_bound, Words.uint32_modulus in Hval.
  apply andb_true_iff in Hval as [Hlo Hhi].
  apply Z.leb_le in Hlo.
  apply Z.ltb_lt in Hhi.
  lia.
Qed.

(**
  [cmp_u32] reduces [Operations.compare] on in-range 32-bit unsigned words to the
  corresponding boolean integer comparison.

  Takes [op] ([Operations.cmp_op]) which selects the comparison operator.
  Takes [left] ([Z]) which is the left unsigned operand.
  Takes [right] ([Z]) which is the right unsigned operand.
*)
Local Lemma cmp_u32 :
  forall op left right,
    0 <= left < 4294967296 ->
    0 <= right < 4294967296 ->
    Operations.compare op
      {| Words.value_kind := Words.Uint32; Words.value_integer := left |}
      {| Words.value_kind := Words.Uint32; Words.value_integer := right |} =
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
  [destruct_arg] extracts one named argument from [Hargs].
*)
Local Ltac destruct_arg name :=
  let v := fresh "v" in
  let Hv := fresh "Hv" in
  match goal with
  | Hargs : context [H.lookup name ?a] |- _ =>
      destruct (H.lookup name a) as [v|] eqn:Hv;
      cbn in Hargs;
      [| discriminate]
  end.

(**
  [solve_priority_vc] unpacks the six arguments of [componentPriorityLess], splits the
  two boolean root flags, and discharges the straight-line WP.
*)
Local Ltac solve_priority_vc :=
  cbn -[GoEffects.wp Core.normalize64 Words.normalize];
  split;
  [| exact I];
  unfold GoEffects.fn_vc;
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb];
  split;
  [reflexivity |];
  intros a vals rho0 Hargs Hprep Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  destruct_arg "itemRoot";
  destruct_arg "itemSection";
  destruct_arg "itemIndex";
  destruct_arg "otherRoot";
  destruct_arg "otherSection";
  destruct_arg "otherIndex";
  injection Hargs as <-;
  unfold E.prepare_function in Hprep;
  cbn [body GoEffects.program exported_program E.functions
       H.lookup String.eqb Ascii.eqb Bool.eqb] in Hprep;
  match type of Hprep with
  | context [E.function_metadata_valid ?p ?f] =>
      replace (E.function_metadata_valid p f) with true in Hprep
        by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  replace (H.values_match nil nil) with true in Hprep by reflexivity;
  match type of Hprep with
  | context [H.values_match ?vs ?ts] =>
      let Hvm := fresh "Hvm" in
      destruct (H.values_match vs ts) eqn:Hvm;
      [| discriminate]
  end;
  inversion Hprep;
  subst;
  clear Hprep;
  match goal with
  | Hvm : H.values_match _ _ = true |- _ =>
      cbn -[Memory.typed] in Hvm
  end;
  repeat match goal with
  | H : (_ && _)%bool = true |- _ =>
      apply andb_true_iff in H;
      destruct H
  end;
  repeat match goal with
  | Hty : Memory.typed _ ?v = true |- _ =>
      is_var v;
      destruct v;
      cbn [Memory.typed] in Hty;
      try discriminate
  | Hty : Memory.scalar_valid _ ?s = true |- _ =>
      is_var s;
      destruct s;
      cbn [Memory.scalar_valid] in Hty;
      try discriminate
  | w : Words.value |- _ =>
      destruct w;
      cbn [Words.typed Words.value_kind Words.kind_eqb Words.value_validb] in *;
      repeat match goal with
      | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
      end;
      try discriminate
  | k : Words.kind |- _ =>
      destruct k;
      cbn [Words.typed Words.kind_eqb] in *;
      try discriminate
  end;
  repeat match goal with
  | flag : bool |- _ => destruct flag
  end;
  repeat match goal with
  | H : Words.typed _ _ = true |- _ =>
      unfold Words.typed, Words.value_validb in H;
      cbn [Words.value_kind Words.value_integer Words.kind_eqb] in H;
      apply andb_true_iff in H; destruct H
  | H : Words.value_validb _ = true |- _ =>
      unfold Words.value_validb in H;
      cbn [Words.value_kind Words.value_integer] in H
  | H : Words.validb Words.Uint32 _ = true |- _ =>
      apply u32_valid_inv in H; destruct H
  end;
  unfold Sem.int, Sem.bool, Sem.result_bool,
         GoEffects.int, GoEffects.bool, GoEffects.result_bool,
         Core.int64_half in *;
  cbn -[Words.normalize Core.normalize64 Z.leb Z.ltb Z.eqb Operations.compare] in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  end;
  repeat match goal with
  | H : H.lookup _ a = Some _ |- _ => rewrite H in *
  end;
  cbn -[Words.normalize Core.normalize64 Z.leb Z.ltb Z.eqb Operations.compare] in *;
  repeat first
    [ (rewrite cmp_u32; [ idtac | lia .. ]);
      cbn -[Words.normalize Core.normalize64 Z.leb Z.ltb Z.eqb Operations.compare] in *
    | match goal with
      | |- context [Z.eqb ?x ?y] =>
          destruct (Z.eqb_spec x y);
          cbn -[Words.normalize Core.normalize64 Z.leb Z.ltb Z.eqb Operations.compare] in *
      | |- context [Z.leb ?x ?y] =>
          destruct (Z.leb_spec x y);
          cbn -[Words.normalize Core.normalize64 Z.leb Z.ltb Z.eqb Operations.compare] in *
      | |- context [Z.ltb ?x ?y] =>
          destruct (Z.ltb_spec x y);
          cbn -[Words.normalize Core.normalize64 Z.leb Z.ltb Z.eqb Operations.compare] in *
      | |- context [Bool.eqb ?x ?y] =>
          destruct (Bool.eqb_spec x y);
          cbn -[Words.normalize Core.normalize64 Z.leb Z.ltb Z.eqb Operations.compare] in *
      end
    ];
  repeat split;
  try reflexivity;
  try tauto;
  try lia;
  try intuition (try reflexivity; try discriminate; try lia).

(**
  [componentPriorityBefore_contract] certifies the lexicographic priority clauses and
  panic-freedom of [componentPriorityLess].
*)
Theorem componentPriorityBefore_contract : subject_goal.
Proof.
  assert (Hboth : (goal_0 /\ goal_1 /\ goal_2) /\ goal_3);
    [split | unfold subject_goal; tauto].
  - rh_subject_combine.
    lazymatch goal with
    | |- Triple.holds _ ?fn ?pre ?post =>
        apply (GoEffects.triple_of_vc fn pre post rh_specs rh_invariants)
    end.
    solve_priority_vc.
  - unfold goal_3.
    lazymatch goal with
    | |- GoEffects.never_panics ?fn ?pre =>
        apply (GoEffects.nopanic_of_vc fn pre rh_specs rh_invariants)
    end.
    solve_priority_vc.
Qed.

(**
  [componentPriorityBefore_contract_nostuck] certifies progress for
  [componentPriorityLess].
*)
Theorem componentPriorityBefore_contract_nostuck : nostuck_goal.
Proof.
  unfold nostuck_goal.
  lazymatch goal with
  | |- GoEffects.never_stuck ?fn ?pre =>
      apply (GoEffects.nostuck_of_vc fn pre (fun _ _ => True) True rh_specs rh_invariants)
  end.
  - vm_compute.
    reflexivity.
  - solve_priority_vc.
Qed.
