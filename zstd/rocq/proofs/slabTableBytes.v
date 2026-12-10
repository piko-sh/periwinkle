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
From RH.Subjects.proofs.slabTableBytes Require Import slabTableBytes_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [slabTableBytes_contract] proves the slab-table byte-size bounds and panic-freedom
  contract for [slabTableBytes].
*)
Theorem slabTableBytes_contract : subject_goal.
Proof.
  assert (Hall : (goal_0 /\ goal_1 /\ goal_2) /\ goal_3);
    [split | unfold subject_goal; tauto].
  - rh_subject_vc rh_specs rh_invariants.
    all: repeat match goal with
    | Hquotient : context [Z.quot 2147483640 2] |- _ =>
        change (Z.quot 2147483640 2) with 1073741820 in Hquotient
    | Hquotient : context [Z.quot 2147483640 4] |- _ =>
        change (Z.quot 2147483640 4) with 536870910 in Hquotient
    | Hbranch : _ \/ _ |- _ => destruct Hbranch
    | Hpair : _ /\ _ |- _ => destruct Hpair
    end.
    all: rh_word_normalize.
    all: try discriminate.
    all: try congruence.
    all: lia.
  - unfold goal_3.
    rh_nopanic rh_specs rh_invariants.
Qed.

(**
  [slabTableBytes_contract_nostuck] proves progress for [slabTableBytes] on all inputs.
*)
Theorem slabTableBytes_contract_nostuck : nostuck_goal.
Proof. rh_subject_nostuck rh_specs rh_invariants. Qed.
