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
From Proofs.proofs.lib Require Import EntryHeapAll GraphVerify.
From RH.Subjects.proofs.wire.finaliseDAGNodeDepth Require Import
  finaliseDAGNodeDepth_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [finalise_dag_depth_all] discharges the depth limit check, exact [maxChildDepth + 1]
  increment, non-truncating [uint16] storage via
  [GraphVerify.dag_depth_uint16_non_truncating], panic-freedom, and progress for
  [finaliseDAGNodeDepth].
*)
Local Lemma finalise_dag_depth_all :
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
      all: change (2 ^ 32) with 4294967296 in *.
      all: repeat match goal with
      | |- _ /\ _ => split
      | |- _ -> _ => intro
      | Hpair : _ /\ _ |- _ => destruct Hpair
      | |- context [?value mod 4294967296] =>
          rewrite (Z.mod_small value 4294967296) by lia
      end.
      all: try match goal with
      | Hlt : ?child < ?cap, Hcap : ?cap <= 65535
        |- Z.land (?child + 1) 65535 mod 4294967296 = ?child + 1 =>
          pose proof (dag_depth_uint16_non_truncating child cap ltac:(lia) Hlt Hcap);
          replace (Z.land (child + 1) 65535) with (child + 1) by
            (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia;
             change (2 ^ 16) with 65536; rewrite Z.mod_small by lia; reflexivity);
          rewrite Z.mod_small by lia;
          reflexivity
      end.
      all: try congruence.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [finaliseDAGNodeDepth_contract] proves that [finaliseDAGNodeDepth] enforces
  [MaxDepth], computes [maxChildDepth + 1] without overflow, never truncates the 16-bit
  depth when [maxDepth <= 65535], and never panics.
*)
Theorem finaliseDAGNodeDepth_contract : subject_goal.
Proof.
  destruct finalise_dag_depth_all as
    ((Hmax_depth & Hnext_depth & Hdepth_fits) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [finaliseDAGNodeDepth_contract_nostuck] proves progress for [finaliseDAGNodeDepth] on
  all inputs.
*)
Theorem finaliseDAGNodeDepth_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 finalise_dag_depth_all)).
Qed.
