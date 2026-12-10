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
From RH.Subjects.proofs.wire.canonicalF64Raw Require Import canonicalF64Raw_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [canonicalF64Raw_contract] proves canonical IEEE 754 float64 bit normalisation and
  panic-freedom for [canonicalF64Raw].
*)
Theorem canonicalF64Raw_contract : subject_goal.
Proof.
  assert (Hall : (goal_0 /\ goal_1 /\ goal_2 /\ goal_3) /\ goal_4);
    [split | unfold subject_goal; tauto].
  - rh_subject_vc rh_specs rh_invariants.
    all: repeat match goal with
    | Hnegative_zero : ?bits = 9223372036854775808 |- _ =>
        subst bits; try (exfalso; vm_compute in *; lia)
    | Hbranch : _ \/ _ |- _ => destruct Hbranch
    end.
    all: lia.
  - unfold goal_4.
    rh_nopanic rh_specs rh_invariants.
Qed.

(**
  [canonicalF64Raw_contract_nostuck] proves progress for [canonicalF64Raw] on all
  inputs.
*)
Theorem canonicalF64Raw_contract_nostuck : nostuck_goal.
Proof. rh_subject_nostuck rh_specs rh_invariants. Qed.
