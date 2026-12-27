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
From RH.Subjects.proofs.wire.validateSectionBoundsCore Require Import
  validateSectionBoundsCore_contract_subject.
Open Scope Z_scope.

(**
  [ldiff_7_eq_mul8] proves that clearing the low three bits of a non-negative integer
  rounds it down to the nearest multiple of eight.

  Takes [n] ([Z]) which is the non-negative integer to round down.
*)
Local Lemma ldiff_7_eq_mul8 (n : Z) : 0 <= n -> Z.ldiff n 7 = 8 * (n / 8).
Proof.
  intros Hn.
  replace (8 * (n / 8)) with (Z.shiftl (Z.shiftr n 3) 3)
    by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia).
  apply Z.bits_inj'.
  intros k Hk.
  rewrite Z.ldiff_spec, Z.shiftl_spec by lia.
  destruct (Z_lt_dec k 3).
  - assert (Hk_small : k = 0 \/ k = 1 \/ k = 2) by lia.
    destruct Hk_small as [-> | [-> | ->]]; simpl; rewrite ?andb_false_r; reflexivity.
  - rewrite Z.shiftr_spec by lia.
    replace (k - 3 + 3) with k by lia.
    replace (Z.testbit 7 k) with false
      by (symmetry; apply Z.bits_above_log2; [lia | simpl; lia]).
    rewrite andb_true_r.
    reflexivity.
Qed.

(**
  [land_mul8_7] proves that any multiple of eight has its low three bits cleared.

  Takes [q] ([Z]) which is the quotient multiplied by eight.
*)
Local Lemma land_mul8_7 (q : Z) : Z.land (8 * q) 7 = 0.
Proof.
  replace (8 * q) with (Z.shiftl q 3)
    by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 3) with 8; lia).
  apply Z.bits_inj'.
  intros k Hk.
  rewrite Z.land_spec, Z.shiftl_spec, Z.bits_0 by lia.
  destruct (Z_lt_dec k 3).
  - assert (Hk_small : k = 0 \/ k = 1 \/ k = 2) by lia.
    destruct Hk_small as [-> | [-> | ->]]; simpl; rewrite ?andb_false_l; reflexivity.
  - replace (Z.testbit 7 k) with false
      by (symmetry; apply Z.bits_above_log2; [lia | simpl; lia]).
    rewrite andb_false_r.
    reflexivity.
Qed.

(**
  [validateSectionBoundsCore_contract] proves section-offset alignment, length bounds,
  and panic-freedom for [validateSectionBoundsCore].

  On the success path the test [offset != aligned] is false. The proof recovers the
  equality from the negated Boolean before it substitutes.
*)
Theorem validateSectionBoundsCore_contract : subject_goal.
Proof.
  assert (Hall : (goal_0 /\ goal_1 /\ goal_2) /\ goal_3);
    [split | unfold subject_goal; tauto].
  - rh_subject_vc rh_specs rh_invariants.
    all: repeat match goal with
    | Heq : Z.eqb _ _ <> false |- _ => apply Bool.not_false_iff_true in Heq
    | Heq : Z.eqb ?x ?y = true |- _ => apply Z.eqb_eq in Heq; subst x
    | |- context [Z.ldiff (?c + 7) 7] => rewrite (ldiff_7_eq_mul8 (c + 7)) by lia
    | Hctx : context [Z.ldiff (?c + 7) 7] |- _ =>
        rewrite (ldiff_7_eq_mul8 (c + 7)) in Hctx by lia
    | |- context [Words.normalize Words.Uint64 (8 * ((?c + 7) / 8))] =>
        pose proof (Z.div_mod (c + 7) 8 ltac:(lia));
        pose proof (Z.mod_pos_bound (c + 7) 8 ltac:(lia));
        rewrite (rh_normalize_uint64_id (8 * ((c + 7) / 8))) by lia
    | Hctx : context [Words.normalize Words.Uint64 (8 * ((?c + 7) / 8))] |- _ =>
        pose proof (Z.div_mod (c + 7) 8 ltac:(lia));
        pose proof (Z.mod_pos_bound (c + 7) 8 ltac:(lia));
        rewrite (rh_normalize_uint64_id (8 * ((c + 7) / 8))) in Hctx by lia
    end.
    all: rh_word_normalize.
    all: try match goal with
    | _ : context [(?c + 7) / 8] |- _ =>
        pose proof (Z.div_mod (c + 7) 8 ltac:(lia));
        pose proof (Z.mod_pos_bound (c + 7) 8 ltac:(lia))
    end.
    all: repeat match goal with
    | |- _ /\ _ => split
    | |- _ -> _ => intro
    end.
    all: try (subst; rewrite land_mul8_7; reflexivity).
    all: try (rewrite land_mul8_7; reflexivity).
    all: lia.
  - unfold goal_3.
    rh_nopanic rh_specs rh_invariants.
Qed.

(**
  [validateSectionBoundsCore_contract_nostuck] proves progress for
  [validateSectionBoundsCore] on all inputs.
*)
Theorem validateSectionBoundsCore_contract_nostuck : nostuck_goal.
Proof. rh_subject_nostuck rh_specs rh_invariants. Qed.
