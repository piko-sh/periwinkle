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

From Stdlib Require Import ZArith Bool Lia.
From RocqHopper.RH Require Import ApiV2.
From RH.Subjects.proofs.compatibility.alignUpWire Require Import alignUpWire_contract_subject.
Open Scope Z_scope.

(**
  [ldiff_nonneg_bound] proves that clearing bits from an unsigned 64-bit value
  preserves non-negativity and the unsigned 64-bit upper bound.

  Takes [x] ([Z]) which is the unsigned 64-bit input value.
  Takes [m] ([Z]) which is the non-negative bitmask to clear.
*)
Local Lemma ldiff_nonneg_bound (x m : Z) :
  0 <= x < 18446744073709551616 -> 0 <= m -> 0 <= Z.ldiff x m < 18446744073709551616.
Proof.
  intros Hx Hm.
  assert (Hnon_negative : 0 <= Z.ldiff x m).
  { apply Z.ldiff_nonneg.
    left.
    lia. }
  split; [exact Hnon_negative |].
  assert (Hquotient : Z.ldiff x m / 2 ^ 64 = 0).
  { rewrite <- Z.shiftr_div_pow2 by lia.
    apply Z.bits_inj'.
    intros k Hk.
    rewrite Z.shiftr_spec, Z.ldiff_spec, Z.bits_0 by lia.
    replace (Z.testbit x (k + 64)) with false; [reflexivity |].
    symmetry.
    replace (Z.testbit x (k + 64)) with (Z.testbit (Z.shiftr x 64) k)
      by (rewrite Z.shiftr_spec by lia; reflexivity).
    rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 64) with 18446744073709551616.
    rewrite Z.div_small by lia.
    apply Z.bits_0. }
  change (2 ^ 64) with 18446744073709551616 in Hquotient.
  pose proof (Z.div_mod (Z.ldiff x m) 18446744073709551616 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.ldiff x m) 18446744073709551616 ltac:(lia)).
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
  [alignUpWire_contract] proves wire-size alignment and panic-freedom for
  [alignUpWire].
*)
Theorem alignUpWire_contract : subject_goal.
Proof.
  assert (Hall : (goal_0 /\ goal_1) /\ goal_2); [split | unfold subject_goal; tauto].
  - rh_subject_vc rh_specs rh_invariants.
    all: match goal with
    | |- Z.land (Words.normalize Words.Uint64 (Z.ldiff ?t (?a - 1))) (?a - 1) = 0 =>
        rewrite (rh_normalize_uint64_id (Z.ldiff t (a - 1)))
          by (apply ldiff_nonneg_bound; lia);
        apply land_ldiff_same
    end.
  - unfold goal_2.
    rh_nopanic rh_specs rh_invariants.
Qed.

(**
  [alignUpWire_contract_nostuck] proves progress for [alignUpWire] on all inputs.
*)
Theorem alignUpWire_contract_nostuck : nostuck_goal.
Proof. rh_subject_nostuck rh_specs rh_invariants. Qed.
