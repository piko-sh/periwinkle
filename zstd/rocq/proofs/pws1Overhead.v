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
From RH.Subjects.proofs.pws1Overhead Require Import pws1Overhead_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [pws1Overhead_contract] proves the frame overhead bounds and panic-freedom contract
  for [pws1Overhead].
*)
Theorem pws1Overhead_contract : subject_goal.
Proof.
  assert (H : (goal_0 /\ goal_1) /\ goal_2); [split | unfold subject_goal; tauto].
  - rh_subject_vc rh_specs rh_invariants.
    all: rewrite ?Z.shiftr_div_pow2 by lia;
      change (2 ^ 4) with 16 in *;
      repeat match goal with
      | |- context [Z.quot ?x 16] => rewrite (Z.quot_div_nonneg x 16) by lia
      | H : context [Z.quot ?x 16] |- _ => rewrite (Z.quot_div_nonneg x 16) in H by lia
      end;
      try match goal with
      | |- context [?x / 16] =>
          pose proof (Z.div_mod x 16 ltac:(lia));
          pose proof (Z.mod_pos_bound x 16 ltac:(lia));
          rh_word_normalize; lia
      end;
      rh_word_normalize; lia.
  - unfold goal_2. rh_nopanic rh_specs rh_invariants.
Qed.

(**
  [pws1Overhead_contract_nostuck] proves progress for [pws1Overhead] on all inputs.
*)
Theorem pws1Overhead_contract_nostuck : nostuck_goal.
Proof. rh_subject_nostuck rh_specs rh_invariants. Qed.
