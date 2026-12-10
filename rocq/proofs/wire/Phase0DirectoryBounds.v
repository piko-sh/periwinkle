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
From RH.Subjects.proofs.wire.Phase0DirectoryBounds Require Import
  validateHeaderDirectoryBounds_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [phase0_dir_bounds_all] discharges all postconditions, panic-freedom, and progress for
  [validateHeaderDirectoryBounds] in a single VC pass.
*)
Local Lemma phase0_dir_bounds_all :
  (goal_0 /\ goal_1 /\ goal_2) /\ goal_3 /\ nostuck_goal.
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
      all: try match goal with
      | Hneg : Z.land ?val ?mask < 0 |- _ =>
          pose proof (rh_land_bound32 val mask ltac:(lia) ltac:(lia)); lia
      | Hhi : 4294967296 <= Z.land ?val ?mask |- _ =>
          pose proof (rh_land_bound32 val mask ltac:(lia) ltac:(lia)); lia
      end.
      all: unfold RSE.wrap_u, RSE.modulus in *.
      all: change (2 ^ 64) with 18446744073709551616 in *.
      all: repeat match goal with
      | |- _ /\ _ => split
      | |- _ -> _ => intro
      | Hpair : _ /\ _ |- _ => destruct Hpair
      | Himp : ?prem -> ?conc, Hprem : ?prem |- _ => specialize (Himp Hprem)
      | |- context [?value mod 18446744073709551616] =>
          rewrite (Z.mod_small value 18446744073709551616) by lia
      | |- (_ \/ _) => first [left; lia | right; lia]
      end.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [validateHeaderDirectoryBounds_contract] proves that [validateHeaderDirectoryBounds]
  returns either [nil] or [ErrTruncated] and checks short-header and full-header
  directory bounds without panicking.
*)
Theorem validateHeaderDirectoryBounds_contract : subject_goal.
Proof.
  destruct phase0_dir_bounds_all as
    ((Hreturn_code & Hshort_header & Hfull_header) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [validateHeaderDirectoryBounds_contract_nostuck] proves progress for
  [validateHeaderDirectoryBounds] on all valid inputs.
*)
Theorem validateHeaderDirectoryBounds_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 phase0_dir_bounds_all)).
Qed.
