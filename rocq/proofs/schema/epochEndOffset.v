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
From RH.Subjects.proofs.schema.epochEndOffset
  Require Import epochEndOffset_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [alignUp_spec_8] supplies the 8-byte alignment summary for [alignUp] used by
  [epochEndOffset].

  Takes [callee] ([string]) which names the called function.
*)
Local Definition alignUp_spec_8 (callee : string) : Sem.spec :=
  if String.eqb callee "alignUp" then
    Sem.Spec
      (fun args =>
         Sem.int args "alignment" = 8 /\
         0 <= Sem.int args "value" <= 2147483640)
      (fun args res =>
         Z.land (Sem.result_int res) 7 = 0 /\
         Sem.result_int res >= Sem.int args "value")
  else
    Sem.no_spec.

(**
  [alignUp_trivial_specs] supplies a trivial callee summary for [alignUp] when
  discharging panic-freedom and progress.

  Takes [callee] ([string]) which names the called function.
*)
Local Definition alignUp_trivial_specs (callee : string) : Sem.spec :=
  if String.eqb callee "alignUp" then
    Sem.Spec (fun _ => True) (fun _ _ => True)
  else
    Sem.no_spec.

(**
  [ldiff_7_div8] shows that clearing the low three bits rounds a non-negative integer
  down to a multiple of 8.

  Takes [value] ([Z]) which is non-negative.
*)
Local Lemma ldiff_7_div8 :
  forall value,
    0 <= value ->
    Z.ldiff value 7 = 8 * (value / 8).
Proof.
  intros value Hnonneg.
  replace (8 * (value / 8)) with (Z.shiftl (Z.shiftr value 3) 3)
    by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia;
        change (2 ^ 3) with 8;
        lia).
  change 7 with (Z.ones 3).
  apply Z.bits_inj'.
  intros bit Hbit.
  rewrite Z.ldiff_spec, Z.shiftl_spec by lia.
  destruct (Z_lt_dec bit 3).
  - rewrite Z.ones_spec_low, andb_false_r, Z.testbit_neg_r by lia.
    reflexivity.
  - rewrite Z.ones_spec_high, andb_true_r, Z.shiftr_spec by lia.
    replace (bit - 3 + 3) with bit by lia.
    reflexivity.
Qed.

(**
  [land_ldiff_7] shows that clearing the low three bits yields an 8-byte aligned
  integer.

  Takes [value] ([Z]) which is any integer.
*)
Local Lemma land_ldiff_7 :
  forall value,
    Z.land (Z.ldiff value 7) 7 = 0.
Proof.
  intros value.
  apply Z.bits_inj'.
  intros bit Hbit.
  rewrite Z.land_spec, Z.ldiff_spec, Z.bits_0 by lia.
  destruct (Z.testbit value bit), (Z.testbit 7 bit); reflexivity.
Qed.

(**
  [aligned8_nonzero_ge8] proves that any positive integer aligned to 8 bytes is at least
  8.

  Takes [value] ([Z]) which is positive and satisfies [Z.land value 7 = 0].
*)
Local Lemma aligned8_nonzero_ge8 :
  forall value,
    0 < value ->
    Z.land value 7 = 0 ->
    value >= 8.
Proof.
  intros value Hpos Hmask.
  change 7 with (Z.ones 3) in Hmask.
  rewrite Z.land_ones in Hmask by lia.
  change (2 ^ 3) with 8 in Hmask.
  pose proof (Z.div_mod value 8 ltac:(lia)) as Hdivmod.
  lia.
Qed.

(**
  [epochEndOffset_contract] certifies that [epochEndOffset] returns an 8-byte aligned
  offset at least [cursor], and at least 8 for epoch zero.
*)
Theorem epochEndOffset_contract : subject_goal.
Proof.
  assert (Hboth : (goal_0 /\ goal_1 /\ goal_2) /\ goal_3);
    [split | unfold subject_goal; tauto].
  - rh_subject_vc alignUp_spec_8 rh_invariants.
    all: change (8 - 1) with 7 in *;
      change (Z.land 8 7) with 0 in *;
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      end;
      try match goal with
      | |- Z.land (Words.normalize Words.Uint32 (Z.ldiff ?total 7)) 7 = 0 =>
          rewrite (rh_normalize_uint32_id (Z.ldiff total 7))
            by (rewrite ldiff_7_div8 by lia;
                pose proof (Z.div_mod total 8 ltac:(lia));
                pose proof (Z.mod_pos_bound total 8 ltac:(lia));
                lia);
          apply land_ldiff_7
      | |- Words.normalize Words.Uint32 (Z.ldiff ?total 7) >= _ =>
          rewrite (rh_normalize_uint32_id (Z.ldiff total 7))
            by (rewrite ldiff_7_div8 by lia;
                pose proof (Z.div_mod total 8 ltac:(lia));
                pose proof (Z.mod_pos_bound total 8 ltac:(lia));
                lia);
          rewrite ldiff_7_div8 by lia;
          pose proof (Z.div_mod total 8 ltac:(lia));
          pose proof (Z.mod_pos_bound total 8 ltac:(lia));
          lia
      | Hmask : Z.land ?v 7 = 0 |- _ =>
          pose proof (aligned8_nonzero_ge8 v ltac:(lia) Hmask)
      end;
      try lia.
  - unfold goal_3.
    rh_nopanic alignUp_trivial_specs rh_invariants.
Qed.

(**
  [epochEndOffset_contract_nostuck] certifies progress for [epochEndOffset].
*)
Theorem epochEndOffset_contract_nostuck : nostuck_goal.
Proof.
  rh_subject_nostuck alignUp_trivial_specs rh_invariants.
Qed.
