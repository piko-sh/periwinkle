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
From Proofs.proofs.lib Require Import TileTranspose.
From RH.Subjects.proofs.swapGroups Require Import swapGroups_contract_subject.

Open Scope string_scope.
Open Scope Z_scope.

(**
  [norm64_eq_u64] equates unsigned 64-bit word normalisation in the Go semantics with
  [TileTranspose.u64].

  Takes [value] ([Z]) which is the integer being normalised.
*)
Local Lemma norm64_eq_u64 : forall value,
  Words.normalize Words.Uint64 value = TileTranspose.u64 value.
Proof.
  intros value.
  rewrite TileTranspose.u64_eq_mod.
  unfold Words.normalize, Words.modulus, Words.lower_bound, Words.upper_bound,
    TileTranspose.u64_mod.
  cbn.
  rewrite Z.sub_0_r, Z.add_0_r.
  reflexivity.
Qed.

(**
  [shiftr_u64_bound] proves that right-shifting an unsigned 64-bit integer by a
  non-negative amount keeps it within the unsigned 64-bit range.

  Takes [word] ([Z]) which is the unsigned 64-bit input word.
  Takes [shift_amount] ([Z]) which is the non-negative shift count.
*)
Local Lemma shiftr_u64_bound : forall word shift_amount,
  0 <= word < TileTranspose.u64_mod ->
  0 <= shift_amount ->
  0 <= Z.shiftr word shift_amount < TileTranspose.u64_mod.
Proof.
  intros word shift_amount Hword Hshift.
  rewrite Z.shiftr_div_pow2 by exact Hshift.
  pose proof (Z.pow_pos_nonneg 2 shift_amount ltac:(lia) Hshift).
  split.
  - apply Z.div_pos; lia.
  - pose proof (Z.div_le_upper_bound word (2 ^ shift_amount) word
      ltac:(lia) ltac:(nia)).
    lia.
Qed.

(**
  [swapGroups_contract] proves the functional specification and panic freedom of
  [swapGroups].
*)
Theorem swapGroups_contract : subject_goal.
Proof.
  assert (Hgoals : (goal_0 /\ goal_1) /\ goal_2).
  - split.
    + rh_subject_vc rh_specs rh_invariants.
      all:
        unfold TileTranspose.u64_mod in *;
        repeat match goal with
        | |- context [Words.normalize Words.Uint64 (Z.shiftl ?word ?shift_amount)] =>
            rewrite (norm64_eq_u64 (Z.shiftl word shift_amount))
        end;
        repeat match goal with
        | |- context [Words.normalize Words.Uint64 (Z.shiftr ?word ?shift_amount)] =>
            rewrite (rh_normalize_uint64_id (Z.shiftr word shift_amount)) by
              (apply shiftr_u64_bound; unfold TileTranspose.u64_mod; lia)
        | |- context [Words.normalize Words.Uint64 (Z.land ?lhs ?rhs)] =>
            rewrite (rh_normalize_uint64_id (Z.land lhs rhs)) by
              (apply TileTranspose.land_u64_bound;
               [ apply Z.lxor_nonneg;
                 split; intro; try apply Z.shiftr_nonneg; lia
               | unfold TileTranspose.u64_mod; lia ])
        | |- context [Words.normalize Words.Uint64 (Z.lxor ?lhs ?rhs)] =>
            rewrite (rh_normalize_uint64_id (Z.lxor lhs rhs)) by
              (apply TileTranspose.lxor_u64_bound;
               first
                 [ apply TileTranspose.u64_bound
                 | apply shiftr_u64_bound; unfold TileTranspose.u64_mod; lia
                 | apply TileTranspose.land_u64_bound;
                   [ apply Z.lxor_nonneg;
                     split; intro; try apply Z.shiftr_nonneg; lia
                   | unfold TileTranspose.u64_mod; lia ]
                 | unfold TileTranspose.u64_mod; lia ])
        end;
        unfold TileTranspose.u64, TileTranspose.u64_mask;
        reflexivity.
    + unfold goal_2.
      rh_nopanic rh_specs rh_invariants.
  - unfold subject_goal.
    tauto.
Qed.

(**
  [swapGroups_contract_nostuck] proves that [swapGroups] never gets stuck under its
  contract preconditions.
*)
Theorem swapGroups_contract_nostuck : nostuck_goal.
Proof.
  rh_subject_nostuck rh_specs rh_invariants.
Qed.
