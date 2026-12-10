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
From RH.Subjects.proofs.wire.checkTreeExternalRoots Require Import
  checkTreeExternalRoots_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [tree_external_roots_all] discharges external root count bounds, strict non-empty root
  checking, panic-freedom, and progress for [checkTreeExternalRoots].
*)
Local Lemma tree_external_roots_all :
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
      all: unfold RSE.wrap_u, RSE.modulus in *.
      all: change (2 ^ 64) with 18446744073709551616 in *.
      all: repeat match goal with
      | |- _ /\ _ => split
      | |- _ -> _ => intro
      | Hpair : _ /\ _ |- _ => destruct Hpair
      | Htrue : ?flag = true |- _ => is_var flag; subst flag
      | Hfalse : ?flag = false |- _ => is_var flag; subst flag
      | Hmod : context [?value mod 18446744073709551616] |- _ =>
          rewrite (Z.mod_small value 18446744073709551616) in Hmod by lia
      | |- context [?value mod 18446744073709551616] =>
          rewrite (Z.mod_small value 18446744073709551616) by lia
      | |- (?flag <> true \/ _) =>
          destruct flag; [right; lia | left; discriminate]
      end.
      all: try congruence.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [checkTreeExternalRoots_contract] proves that [checkTreeExternalRoots] rejects missing
  strict roots and excessive external root counts with [ErrNonCanonical] without
  panicking.
*)
Theorem checkTreeExternalRoots_contract : subject_goal.
Proof.
  destruct tree_external_roots_all as
    ((Hmissing_root & Hexcess_roots & Hvalid_roots) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [checkTreeExternalRoots_contract_nostuck] proves progress for [checkTreeExternalRoots]
  on all inputs.
*)
Theorem checkTreeExternalRoots_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 tree_external_roots_all)).
Qed.
