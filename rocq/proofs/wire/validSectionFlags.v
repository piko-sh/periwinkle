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
From RH.Subjects.proofs.wire.validSectionFlags Require Import
  validSectionFlags_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [validSectionFlags_contract] proves section-flag validation and panic-freedom for
  [validSectionFlags].
*)
Theorem validSectionFlags_contract : subject_goal.
Proof.
  assert (Hall : (goal_0 /\ goal_1 /\ goal_2) /\ goal_3);
    [split | unfold subject_goal; tauto].
  - rh_subject_combine.
    match goal with
    | |- Triple.holds _ ?fn ?pre ?post =>
        apply (GoEffectsExt.triple_of_vc_x3 fn pre post rh_specs rh_invariants)
    end.
    rh_slices_vc_step.
    all: repeat match goal with
    | |- _ /\ _ => split
    | |- _ -> _ => intro
    | |- _ <-> _ => split; intro
    | Hbranch : _ \/ _ |- _ => destruct Hbranch
    end.
    all: try congruence.
    all: lia.
  - unfold goal_3, Sem.never_panics.
    apply (GoEffectsExt.nopanic_of_vc_x3 body _ rh_specs rh_invariants).
    rh_slices_vc_step.
Qed.

(**
  [validSectionFlags_contract_nostuck] proves progress for [validSectionFlags] on all
  inputs.
*)
Theorem validSectionFlags_contract_nostuck : nostuck_goal.
Proof.
  unfold nostuck_goal, Sem.never_stuck.
  apply (GoEffectsExt.nostuck_of_vc_x3
           body _ (fun _ _ => True) True rh_specs rh_invariants);
    [vm_compute; reflexivity | rh_slices_vc_step].
Qed.
