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
From RocqHopper.Spec Require Import RSE.
From RocqHopper.RH Require Import ApiV2.
From RH.Subjects.proofs.schema.checkedASTLength
  Require Import checkedASTLength_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [wrap_u64_id] eliminates [RSE.wrap_u 64] on in-range unsigned integers.

  Takes [value] ([Z]) which lies in [0 <= value < 2^64].
*)
Local Lemma wrap_u64_id :
  forall value,
    0 <= value < 18446744073709551616 ->
    RSE.wrap_u 64 value = value.
Proof.
  intros value Hbound.
  unfold RSE.wrap_u, RSE.modulus.
  apply Z.mod_small.
  exact Hbound.
Qed.

(**
  [wrap_u32_id] eliminates [RSE.wrap_u 32] on in-range 32-bit unsigned integers.

  Takes [value] ([Z]) which lies in [0 <= value < 2^32].
*)
Local Lemma wrap_u32_id :
  forall value,
    0 <= value < 4294967296 ->
    RSE.wrap_u 32 value = value.
Proof.
  intros value Hbound.
  unfold RSE.wrap_u, RSE.modulus.
  apply Z.mod_small.
  exact Hbound.
Qed.

(**
  [norm_u64_id] eliminates [Words.normalize Words.Uint64] on in-range values.

  Takes [value] ([Z]) which lies in [0 <= value < 2^64].
*)
Local Lemma norm_u64_id :
  forall value,
    0 <= value < 18446744073709551616 ->
    Words.normalize Words.Uint64 value = value.
Proof.
  intros value Hbound.
  apply Words.normalize_uint64_small.
  unfold Words.uint64_modulus.
  exact Hbound.
Qed.

(**
  [norm_u32_id] eliminates [Words.normalize Words.Uint32] on in-range values.

  Takes [value] ([Z]) which lies in [0 <= value < 2^32].
*)
Local Lemma norm_u32_id :
  forall value,
    0 <= value < 4294967296 ->
    Words.normalize Words.Uint32 value = value.
Proof.
  intros value Hbound.
  apply Words.normalize_uint32_small.
  unfold Words.uint32_modulus.
  exact Hbound.
Qed.

(**
  [checkedASTLength_contract] certifies that [checkedASTLength] encodes non-positive
  counts as zero, preserves in-range counts, and reports overflow without silent
  clamping above [MaxUint32].
*)
Theorem checkedASTLength_contract : subject_goal.
Proof.
  assert (Hboth : (goal_0 /\ goal_1 /\ goal_2) /\ goal_3);
    [split | unfold subject_goal; tauto].
  - rh_subject_vc rh_specs rh_invariants.
    all: unfold Core.int64_half in *;
      rewrite ?wrap_u64_id in * by lia;
      rewrite ?norm_u64_id in * by lia;
      rewrite ?wrap_u32_id in * by lia;
      rewrite ?norm_u32_id in * by lia;
      lia.
  - unfold goal_3.
    rh_nopanic rh_specs rh_invariants.
Qed.

(**
  [checkedASTLength_contract_nostuck] certifies progress for [checkedASTLength].
*)
Theorem checkedASTLength_contract_nostuck : nostuck_goal.
Proof.
  rh_subject_nostuck rh_specs rh_invariants.
Qed.
