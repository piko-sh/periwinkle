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
From RH.Subjects.proofs.schema.checkedOffset Require Import checkedOffset_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [align_up_trivial_specs] supplies a trivial specification for [alignUp] when proving
  panic-freedom and progress of [checkedOffset].
*)
Local Definition align_up_trivial_specs : string -> Sem.spec := fun callee_name =>
  if String.eqb callee_name "alignUp" then
    Sem.Spec (fun _ => True) (fun _ _ => True)
  else
    Sem.no_spec.

(**
  [ldiff_nonneg_bound32] proves that clearing bits from an unsigned 32-bit value
  preserves non-negativity and the unsigned 32-bit upper bound.

  Takes [x] ([Z]) which is the unsigned 32-bit input value.
  Takes [m] ([Z]) which is the non-negative bitmask to clear.
*)
Local Lemma ldiff_nonneg_bound32 (x m : Z) :
  0 <= x < 4294967296 -> 0 <= m -> 0 <= Z.ldiff x m < 4294967296.
Proof.
  intros Hx Hm.
  assert (Hnonneg : 0 <= Z.ldiff x m).
  { apply Z.ldiff_nonneg.
    left.
    lia. }
  split; [exact Hnonneg |].
  assert (Hdiv : Z.ldiff x m / 2 ^ 32 = 0).
  { rewrite <- Z.shiftr_div_pow2 by lia.
    apply Z.bits_inj'.
    intros k Hk.
    rewrite Z.shiftr_spec, Z.ldiff_spec, Z.bits_0 by lia.
    replace (Z.testbit x (k + 32)) with false; [reflexivity |].
    symmetry.
    replace (Z.testbit x (k + 32)) with (Z.testbit (Z.shiftr x 32) k)
      by (rewrite Z.shiftr_spec by lia; reflexivity).
    rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 32) with 4294967296.
    rewrite Z.div_small by lia.
    apply Z.bits_0. }
  change (2 ^ 32) with 4294967296 in Hdiv.
  pose proof (Z.div_mod (Z.ldiff x m) 4294967296 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.ldiff x m) 4294967296 ltac:(lia)).
  lia.
Qed.

(**
  [land_ldiff_same] proves that masking a value after clearing the same mask always
  yields zero.

  Takes [x] ([Z]) which is the input integer.
  Takes [m] ([Z]) which is the bitmask cleared and then intersected.
*)
Local Lemma land_ldiff_same (x m : Z) : Z.land (Z.ldiff x m) m = 0.
Proof.
  apply Z.bits_inj'.
  intros k Hk.
  rewrite Z.land_spec, Z.ldiff_spec, Z.bits_0 by lia.
  destruct (Z.testbit x k), (Z.testbit m k); reflexivity.
Qed.

(**
  [pow2_of_land_pred_zero] proves that any integer greater than one whose bitwise
  intersection with its predecessor is zero is an exact power of two.

  Takes [a] ([Z]) which is the candidate power of two.
*)
Local Lemma pow2_of_land_pred_zero (a : Z) :
  1 < a -> Z.land a (a - 1) = 0 -> a = 2 ^ Z.log2 a.
Proof.
  intros Ha Hland.
  pose proof (Z.log2_spec a ltac:(lia)) as [Hle Hlt].
  destruct (Z.eq_dec a (2 ^ Z.log2 a)) as [Heq | Hne]; [exact Heq |].
  exfalso.
  assert (Hlog_nonneg : 0 <= Z.log2 a) by apply Z.log2_nonneg.
  assert (Hbit_a : Z.testbit a (Z.log2 a) = true) by (apply Z.bit_log2; lia).
  assert (Hlog_pred : Z.log2 (a - 1) = Z.log2 a) by (apply Z.log2_unique; lia).
  assert (Hbit_pred : Z.testbit (a - 1) (Z.log2 a) = true).
  { rewrite <- Hlog_pred.
    apply Z.bit_log2.
    lia. }
  assert (Hzero : Z.testbit (Z.land a (a - 1)) (Z.log2 a) = false).
  { rewrite Hland.
    apply Z.bits_0. }
  rewrite Z.land_spec, Hbit_a, Hbit_pred in Hzero by lia.
  discriminate.
Qed.

(**
  [ldiff_pow2_pred] proves that clearing the low [p] bits of a non-negative integer
  rounds it down to the nearest multiple of [2 ^ p].

  Takes [x] ([Z]) which is the non-negative integer to round down.
  Takes [p] ([Z]) which is the non-negative power-of-two exponent.
*)
Local Lemma ldiff_pow2_pred (x p : Z) :
  0 <= x -> 0 <= p -> Z.ldiff x (2 ^ p - 1) = 2 ^ p * (x / 2 ^ p).
Proof.
  intros Hx Hp.
  replace (2 ^ p * (x / 2 ^ p)) with (Z.shiftl (Z.shiftr x p) p)
    by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; lia).
  replace (2 ^ p - 1) with (Z.ones p) by (rewrite Z.ones_equiv; lia).
  apply Z.bits_inj'.
  intros k Hk.
  rewrite Z.ldiff_spec, Z.shiftl_spec by lia.
  destruct (Z_lt_dec k p).
  - rewrite Z.ones_spec_low, andb_false_r, Z.testbit_neg_r by lia.
    reflexivity.
  - rewrite Z.ones_spec_high, andb_true_r, Z.shiftr_spec by lia.
    replace (k - p + p) with k by lia.
    reflexivity.
Qed.

(**
  [checkedOffset_contract] proves the aligned-offset bounds, overflow rejection, and
  panic-freedom contract for [checkedOffset].
*)
Theorem checkedOffset_contract : subject_goal.
Proof.
  assert (Hall : (goal_0 /\ goal_1) /\ goal_2); [split | unfold subject_goal; tauto].
  - rh_subject_vc rh_specs rh_invariants.
    all: try match goal with
    | Hunit : ?alignment <= 1 -> ?result = ?cursor,
      Hpow2 : ?alignment > 1 /\ Z.land ?alignment (?alignment - 1) = 0 /\ _ ->
        ?result >= ?cursor /\ _ |- _ =>
        destruct (Z.eq_dec alignment 1);
          [specialize (Hunit ltac:(lia)) | specialize (Hpow2 ltac:(repeat split; lia))];
          lia
    | |- Z.land (Words.normalize Words.Uint32 (Z.ldiff ?t (?a - 1))) (?a - 1) = 0 =>
        rewrite (rh_normalize_uint32_id (Z.ldiff t (a - 1)))
          by (apply ldiff_nonneg_bound32; lia);
        apply land_ldiff_same
    | Hland : Z.land ?a (?a - 1) = 0 |-
        context [Words.normalize Words.Uint32 (Z.ldiff (?v + (?a - 1)) (?a - 1))] =>
        rewrite (rh_normalize_uint32_id (Z.ldiff (v + (a - 1)) (a - 1)))
          by (apply ldiff_nonneg_bound32; lia);
        pose proof (pow2_of_land_pred_zero a ltac:(lia) Hland) as Hpow;
        pose proof (Z.log2_nonneg a) as Hlog_nonneg;
        rewrite Hpow at 2;
        rewrite (ldiff_pow2_pred (v + (a - 1)) (Z.log2 a) ltac:(lia) Hlog_nonneg);
        rewrite <- Hpow;
        pose proof (Z.div_mod (v + (a - 1)) a ltac:(lia));
        pose proof (Z.mod_pos_bound (v + (a - 1)) a ltac:(lia));
        lia
    end.
  - unfold goal_2.
    rh_nopanic align_up_trivial_specs rh_invariants.
Qed.

(**
  [checkedOffset_contract_nostuck] proves progress for [checkedOffset] on all inputs.
*)
Theorem checkedOffset_contract_nostuck : nostuck_goal.
Proof. rh_subject_nostuck align_up_trivial_specs rh_invariants. Qed.
