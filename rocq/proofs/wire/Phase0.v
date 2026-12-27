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
From RH.Subjects.proofs.wire.Phase0 Require Import
  validateHeaderChecksumPolicy_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [phase0_checksum_all] discharges all postconditions, panic-freedom, and progress for
  [validateHeaderChecksumPolicy] in a single VC pass.

  The generated clauses follow the left-to-right short circuit of Go. The proof decides
  each further guard only after success is established.
*)
Local Lemma phase0_checksum_all :
  (goal_0 /\ goal_1 /\ goal_2 /\ goal_3) /\ goal_4 /\ nostuck_goal.
Proof.
  assert (Hboth :
    Triple.holds GoEffectsExt.returns_x3 body
      (fun args =>
        True /\
        (0 <= Sem.int args "mode" < 256) /\
        (0 <= Sem.int args "flags" < 65536))
      (fun args res =>
        (Sem.result_int res = 0 ->
          Z.land (Sem.int args "flags") 4 = 0 \/
          ~ Sem.bool args "requireFingerprint" = true) /\
        (Sem.result_int res = 0 ->
          Z.land (Sem.int args "flags") 1 <> 0 \/ Sem.int args "payloadCRC32C" = 0) /\
        (Sem.result_int res = 0 /\ Sem.bool args "requireChecksum" = true ->
          Z.land (Sem.int args "flags") 1 <> 0) /\
        (Sem.result_int res = 0 /\ Sem.int args "mode" = 1 ->
          (Z.land (Sem.int args "flags") 1 <> 0 <->
           Sem.bool args "requireChecksum" = true))) /\
    GoEffectsExt.never_panics_x3 body
      (fun args =>
        True /\
        (0 <= Sem.int args "mode" < 256) /\
        (0 <= Sem.int args "flags" < 65536)) /\
    GoEffectsExt.never_stuck_x3 body
      (fun args =>
        True /\
        (0 <= Sem.int args "mode" < 256) /\
        (0 <= Sem.int args "flags" < 65536))).
  - apply (x3_all_of_vc body _ _ rh_specs rh_invariants).
    + vm_compute.
      reflexivity.
    + rh_slices_vc_step.
      all: try match goal with
      | H : Z.land ?val ?mask < 0 |- _ =>
          pose proof (rh_land_bound32 val mask ltac:(lia) ltac:(lia)); lia
      | H : 4294967296 <= Z.land ?val ?mask |- _ =>
          pose proof (rh_land_bound32 val mask ltac:(lia) ltac:(lia)); lia
      end.
      all: repeat match goal with
      | |- _ /\ _ => split
      | |- _ -> _ => intro
      | H : _ /\ _ |- _ => destruct H
      | H : _ \/ _ |- _ => destruct H
      | H : ?flag = true |- _ => is_var flag; subst flag
      | H : ?flag = false |- _ => is_var flag; subst flag
      | |- (_ <-> ?flag = true) =>
          destruct flag;
          split; intro;
          try congruence;
          try lia
      | |- (_ \/ ?flag <> true) =>
          destruct flag; [left; lia | right; discriminate]
      | |- (_ \/ _) => first [left; lia | right; lia]
      end.
      all: cbn in *.
      all: try congruence.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_subject_combine.
    intros args res Hpre Hrun.
    change (RSE.wrap_u 8 1) with 1.
    destruct (Z.eq_dec (Sem.result_int res) 0) as [Hok | Herror]; [| tauto].
    destruct (Hcontract args res Hpre Hrun) as (Hfp & Hsum & Hrequire & Hstrict).
    split; [| split; [| split]].
    + specialize (Hfp Hok).
      destruct (Z.eq_dec (Z.land (Sem.int args "flags") 4) 0); tauto.
    + specialize (Hsum Hok).
      destruct (Z.eq_dec (Z.land (Sem.int args "flags") 1) 0); tauto.
    + destruct (Bool.bool_dec (Sem.bool args "requireChecksum") true); tauto.
    + destruct (Z.eq_dec (Sem.int args "mode") 1) as [Hmode | Hmode]; [| tauto].
      specialize (Hstrict (conj Hok Hmode)).
      destruct (Bool.bool_dec (Sem.bool args "requireChecksum") true); tauto.
Qed.

(**
  [validateHeaderChecksumPolicy_contract] proves that [validateHeaderChecksumPolicy]
  enforces fingerprint requirements, zero checksum fields when absent, and strict or
  compatible checksum flag rules without panicking.
*)
Theorem validateHeaderChecksumPolicy_contract : subject_goal.
Proof.
  destruct phase0_checksum_all as
    ((Hfingerprint & Hchecksum_zero & Hrequire_checksum & Hstrict_mode) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [validateHeaderChecksumPolicy_contract_nostuck] proves progress for
  [validateHeaderChecksumPolicy] on all valid inputs.
*)
Theorem validateHeaderChecksumPolicy_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 phase0_checksum_all)).
Qed.
