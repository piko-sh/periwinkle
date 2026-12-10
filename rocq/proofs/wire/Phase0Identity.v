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
From Proofs.proofs.lib Require Import EntryHeapAll.
From RH.Subjects.proofs.wire.Phase0Identity Require Import
  validateHeaderPhase0Identity_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [phase0_identity_all] discharges all postconditions, panic-freedom, and progress for
  [validateHeaderPhase0Identity] in a single VC pass.
*)
Local Lemma phase0_identity_all : (goal_0 /\ goal_1 /\ goal_2) /\ goal_3 /\ nostuck_goal.
Proof.
  match goal with
  | |- ?clauses /\ _ /\ _ =>
      rh_triple_of_term clauses ltac:(fun ret func pre post =>
        assert (Hboth :
          Triple.holds ret func pre post /\
          GoEffects.never_panics func pre /\
          GoEffects.never_stuck func pre))
  end.
  - apply (fx0_all_of_vc body _ _ rh_specs rh_invariants).
    + vm_compute.
      reflexivity.
    + rh_slices_vc_step.
      all: unfold RSE.wrap_u, RSE.modulus in *.
      all: change (2 ^ 64) with 18446744073709551616 in *.
      all: repeat match goal with
      | |- _ /\ _ => split
      | |- _ -> _ => intro
      | Hmod : context [?value mod 18446744073709551616] |- _ =>
          rewrite (Z.mod_small value 18446744073709551616) in Hmod by lia
      | |- context [?value mod 18446744073709551616] =>
          rewrite (Z.mod_small value 18446744073709551616) by lia
      end.
      all: try congruence.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [validateHeaderPhase0Identity_contract] proves that [validateHeaderPhase0Identity]
  enforces frame byte-length equality, section count limits, valid schema root IDs,
  returns [ErrBoundsViolation] on length mismatch, and never panics.
*)
Theorem validateHeaderPhase0Identity_contract : subject_goal.
Proof.
  destruct phase0_identity_all as
    ((Hidentity_valid & Hlength_mismatch & Hroot_valid) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [validateHeaderPhase0Identity_contract_nostuck] proves progress for
  [validateHeaderPhase0Identity] on all valid inputs.
*)
Theorem validateHeaderPhase0Identity_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 phase0_identity_all)).
Qed.
