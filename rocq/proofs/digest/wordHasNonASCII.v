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
From RH.Subjects.proofs.digest.wordHasNonASCII
  Require Import wordHasNonASCII_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [wordHasNonASCII_contract] certifies that [wordHasNonASCII] tests the 8-byte SWAR
  high-bit mask [0x8080808080808080] without panicking.
*)
Theorem wordHasNonASCII_contract : subject_goal.
Proof.
  unfold subject_goal.
  split.
  - rh_subject_vc rh_specs rh_invariants.
  - unfold goal_1.
    rh_nopanic rh_specs rh_invariants.
Qed.

(**
  [wordHasNonASCII_contract_nostuck] certifies progress for [wordHasNonASCII].
*)
Theorem wordHasNonASCII_contract_nostuck : nostuck_goal.
Proof.
  rh_subject_nostuck rh_specs rh_invariants.
Qed.
