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
From RocqHopper.RH Require Import ApiV2Slices.
From RH.Subjects.proofs.compressedBound Require Import compressedBound_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [compressedBound_contract] proves the upper bound, monotonicity, and panic-freedom
  contract for [compressedBound].
*)
Theorem compressedBound_contract : subject_goal.
Proof.
  assert (H : (goal_0 /\ goal_1) /\ goal_2); [split | unfold subject_goal; tauto].
  - rh_subject_combine.
    apply (GoEffectsExt.triple_of_vc_x3 _ _ _ rh_specs rh_invariants).
    rh_slices_vc_step.
    all: repeat match goal with
    | |- context [Z.quot ?x 128] => rewrite (Z.quot_div_nonneg x 128) by lia
    | H : context [Z.quot ?x 128] |- _ => rewrite (Z.quot_div_nonneg x 128) in H by lia
    | H : context [Z.quot 18446744073709551615 2] |- _ =>
        change (Z.quot 18446744073709551615 2) with 9223372036854775807 in H
    end;
    try match goal with
    | |- context [?x / 128] =>
        pose proof (Z.div_mod x 128 ltac:(lia));
        pose proof (Z.mod_pos_bound x 128 ltac:(lia));
        rh_word_normalize; lia
    end;
    rh_word_normalize; lia.
  - unfold goal_2. rh_nopanic rh_specs rh_invariants.
Qed.

(**
  [compressedBound_contract_nostuck] proves progress for [compressedBound] on all
  inputs.
*)
Theorem compressedBound_contract_nostuck : nostuck_goal.
Proof. unfold nostuck_goal. rh_nostuck rh_specs rh_invariants. Qed.
