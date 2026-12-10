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

From Stdlib Require Import ZArith String Bool List Lia.
From RocqHopper.RH Require Import ApiV2Slices.
From RH.Subjects.proofs.wire.encodeSectionDescriptorCore Require Import
  encodeSectionDescriptorCore_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

Opaque SliceOps.encode_le SliceOps.encode_endian.

(**
  [encodeSectionDescriptorCore_contract] proves descriptor-encoding validity and
  panic-freedom for [encodeSectionDescriptorCore].
*)
Theorem encodeSectionDescriptorCore_contract : subject_goal.
Proof.
  assert (Hall : goal_0 /\ goal_1); [split | unfold subject_goal; tauto].
  - unfold goal_0.
    rh_slices_vc rh_specs rh_invariants.
    all: try (split; intro; try congruence; lia).
  - unfold goal_1.
    rh_slices_nopanic rh_specs rh_invariants.
Qed.

(**
  [encodeSectionDescriptorCore_contract_nostuck] proves progress for
  [encodeSectionDescriptorCore] on all inputs.
*)
Theorem encodeSectionDescriptorCore_contract_nostuck : nostuck_goal.
Proof. rh_slices_nostuck rh_specs rh_invariants. Qed.
