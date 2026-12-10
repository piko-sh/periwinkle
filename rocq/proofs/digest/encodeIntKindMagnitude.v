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
From RocqHopper.Spec Require Import RSE.
From RocqHopper.RH Require Import ApiV2Slices.
From RH.Subjects.proofs.digest.encodeIntKindMagnitude
  Require Import encodeIntKindMagnitude_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [wrap_u64_id] eliminates [RSE.wrap_u 64] on in-range unsigned integers.

  Takes [value] ([Z]) which lies in [0 <= value < 2^64].
*)
Local Lemma wrap_u64_id :
  forall value,
    0 <= value < 18446744073709551616 ->
    RSE.wrap_u 64 value = value.
Proof.
  intros value Hbound.
  unfold RSE.wrap_u, RSE.modulus.
  apply Z.mod_small.
  exact Hbound.
Qed.

(**
  [norm_u64_id] eliminates [Words.normalize Words.Uint64] on in-range values.

  Takes [value] ([Z]) which lies in [0 <= value < 2^64].
*)
Local Lemma norm_u64_id :
  forall value,
    0 <= value < 18446744073709551616 ->
    Words.normalize Words.Uint64 value = value.
Proof.
  intros value Hbound.
  apply Words.normalize_uint64_small.
  unfold Words.uint64_modulus.
  exact Hbound.
Qed.

(**
  [bitnot_neg_int64] proves that bitwise complement on a negative 64-bit signed integer
  evaluates to [-1 - value] after two's-complement wrapping.

  Takes [value] ([Z]) which lies in [-2^63 <= value < 0].
*)
Local Lemma bitnot_neg_int64 :
  forall value,
    -9223372036854775808 <= value < 0 ->
    Core.normalize64
      (Words.normalize Words.Uint64 (Z.pred (- Words.normalize Words.Uint64 value))) =
    Z.pred (- value).
Proof.
  intros value Hbound.
  assert (Hneg : Words.normalize Words.Uint64 value = value + 18446744073709551616).
  { unfold Words.normalize, Words.lower_bound, Words.modulus, Words.uint64_modulus.
    rewrite Z.sub_0_r, Z.add_0_r.
    symmetry.
    apply (Z.mod_unique _ 18446744073709551616 (-1)); lia. }
  rewrite Hneg.
  assert (Hinv :
    Words.normalize Words.Uint64 (Z.pred (- (value + 18446744073709551616))) =
    Z.pred (- value)).
  { unfold Words.normalize, Words.lower_bound, Words.modulus, Words.uint64_modulus.
    rewrite Z.sub_0_r, Z.add_0_r.
    symmetry.
    apply (Z.mod_unique _ 18446744073709551616 (-1)); lia. }
  rewrite Hinv.
  apply Core.normalize64_identity.
  unfold Core.signed64, Core.int64_half.
  lia.
Qed.

(**
  [encodeIntKindMagnitude_contract] certifies that [encodeIntKindMagnitude] maps
  non-negative [int64] values to [(KindUint, uint64(value))] and negative [int64] values
  (including [MinInt64]) to [(KindNint, uint64(^value))].
*)
Theorem encodeIntKindMagnitude_contract : subject_goal.
Proof.
  assert (Hboth : (goal_0 /\ goal_1) /\ goal_2);
    [split | unfold subject_goal; tauto].
  - rh_subject_combine.
    lazymatch goal with
    | |- Triple.holds _ ?fn ?pre ?post =>
        apply (GoEffectsExt.triple_of_vc_x3 fn pre post rh_specs rh_invariants)
    end.
    rh_slices_vc_step.
    all: unfold Core.int64_half, Z.lnot in *;
      rewrite ?bitnot_neg_int64 in * by lia;
      rewrite ?wrap_u64_id in * by lia;
      rewrite ?norm_u64_id in * by lia;
      lia.
  - unfold goal_2.
    apply (GoEffectsExt.nopanic_of_vc_x3 body (fun _ => True) rh_specs rh_invariants).
    rh_slices_vc_step.
Qed.

(**
  [norm_u64_bound] proves that [Words.normalize Words.Uint64] always lies in [[0,
  2^64)].

  Takes [value] ([Z]) which is any integer.
*)
Local Lemma norm_u64_bound :
  forall value,
    0 <= Words.normalize Words.Uint64 value < 18446744073709551616.
Proof.
  intros value.
  unfold Words.normalize, Words.lower_bound, Words.modulus, Words.uint64_modulus.
  rewrite Z.sub_0_r, Z.add_0_r.
  apply Z.mod_pos_bound.
  lia.
Qed.

(**
  [encodeIntKindMagnitude_contract_nostuck] certifies progress for
  [encodeIntKindMagnitude].
*)
Theorem encodeIntKindMagnitude_contract_nostuck : nostuck_goal.
Proof.
  unfold nostuck_goal.
  apply (GoEffectsExt.nostuck_of_vc_x3
           body (fun _ => True) (fun _ _ => True) True rh_specs rh_invariants).
  - vm_compute.
    reflexivity.
  - rh_slices_vc_step.
    all: match goal with
      | H : context [Words.normalize Words.Uint64 ?arg] |- _ =>
          pose proof (norm_u64_bound arg); lia
      end.
Qed.
