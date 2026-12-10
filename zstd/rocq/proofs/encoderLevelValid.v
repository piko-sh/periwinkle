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
From RH.Subjects.proofs.encoderLevelValid Require Import encoderLevelValid_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [encoderLevelValid_contract] proves the valid encoder-level range check and
  panic-freedom contract for [encoderLevelValid].
*)
Theorem encoderLevelValid_contract : subject_goal.
Proof.
  assert (Hall : goal_0 /\ goal_1); [split | unfold subject_goal; tauto].
  - rh_subject_combine.
    apply (GoEffectsExt.triple_of_vc_x3 _ _ _ rh_specs rh_invariants).
    rh_slices_vc_step.
    all: repeat match goal with
    | Hpair : _ /\ _ |- _ => destruct Hpair
    | Hbranch : _ \/ _ |- _ => destruct Hbranch
    end.
    all: try (split; intro).
    all: try discriminate.
    all: try congruence.
    all: lia.
  - unfold goal_1.
    rh_nopanic rh_specs rh_invariants.
Qed.

(**
  [encoderLevelValid_contract_nostuck] proves progress for [encoderLevelValid] on all
  inputs.
*)
Theorem encoderLevelValid_contract_nostuck : nostuck_goal.
Proof. unfold nostuck_goal. rh_nostuck rh_specs rh_invariants. Qed.
