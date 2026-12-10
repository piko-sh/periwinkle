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
From RH.Subjects.proofs.wire.splitsRune Require Import
  splitsRune_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [land_byte_bound] bounds the bitwise conjunction of two unsigned bytes.

  Takes [left] ([Z]) which is an unsigned byte in [[0, 256)].
  Takes [right] ([Z]) which is an unsigned byte in [[0, 256)].
*)
Local Lemma land_byte_bound :
  forall left right : Z,
    0 <= left < 256 ->
    0 <= right < 256 ->
    0 <= Z.land left right < 256.
Proof.
  intros left right Hleft Hright.
  assert (Hnonneg : 0 <= Z.land left right) by (apply Z.land_nonneg; lia).
  split; [exact Hnonneg |].
  destruct (Z.eq_dec (Z.land left right) 0) as [-> | Hnz]; [lia |].
  destruct (Z.eq_dec left 0) as [-> | Hl]; [rewrite Z.land_0_l in Hnz; congruence |].
  assert (Hlog : Z.log2 (Z.land left right) < 8).
  { pose proof (Z.log2_land left right ltac:(lia) ltac:(lia)) as Hle.
    assert (Hlogl : Z.log2 left < 8) by (apply Z.log2_lt_pow2; lia).
    lia. }
  apply Z.log2_lt_pow2 in Hlog; [exact Hlog | lia].
Qed.

(**
  [splits_rune_all] discharges the UTF-8 continuation-byte predicate, panic-freedom, and
  progress for [splitsRune] in one VC pass.
*)
Local Lemma splits_rune_all : goal_0 /\ goal_1 /\ nostuck_goal.
Proof.
  assert (Hboth :
    Triple.holds GoEffectsExt.returns_x3 body
      (fun args => True /\ (0 <= Sem.int args "firstByte" < 256))
      (fun args res =>
        Sem.result_bool res = true <->
        ~ Sem.bool args "skipUTF8" = true /\
        Z.land (Sem.int args "firstByte") 192 = 128) /\
    GoEffectsExt.never_panics_x3 body
      (fun args => True /\ (0 <= Sem.int args "firstByte" < 256)) /\
    GoEffectsExt.never_stuck_x3 body
      (fun args => True /\ (0 <= Sem.int args "firstByte" < 256))).
  - apply (x3_all_of_vc body _ _ rh_specs rh_invariants).
    + vm_compute.
      reflexivity.
    + rh_slices_vc_step.
      all: unfold StringOps3.and8, StringOps2.wrap8 in *.
      all: repeat match goal with
      | |- _ <-> _ => split; intro
      | |- _ /\ _ => split
      | H : _ /\ _ |- _ => destruct H
      | H : context [?value mod 256] |- _ =>
          rewrite (Z.mod_small value 256) in H by (try (apply land_byte_bound; lia); lia)
      | |- context [?value mod 256] =>
          rewrite (Z.mod_small value 256) by (try (apply land_byte_bound; lia); lia)
      | H : context [if ?cond then ?branch else ?branch] |- _ =>
          destruct cond
      | |- context [if ?cond then ?branch else ?branch] =>
          destruct cond
      | flag : bool |- _ => destruct flag
      end.
      all: cbn in *.
      all: try congruence.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [exact Hcontract | split; [exact Hnopanic | exact Hnostuck]].
Qed.

(**
  [splitsRune_contract] proves that [splitsRune] returns [true] if and only if UTF-8
  checking is active and [firstByte] is a continuation byte ([firstByte & 0xC0 ==
  0x80]).
*)
Theorem splitsRune_contract : subject_goal.
Proof.
  destruct splits_rune_all as (Hcontinuation_byte & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [splitsRune_contract_nostuck] proves progress for [splitsRune] on all valid inputs.
*)
Theorem splitsRune_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 splits_rune_all)).
Qed.
