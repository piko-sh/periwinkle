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
From RH.Subjects.proofs.maxCompressedSizeCore Require Import
  maxCompressedSizeCore_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [trivial_specs] supplies trivial specifications for [pws1Overhead] and
  [compressedBound] when proving panic-freedom and progress of [maxCompressedSizeCore].
*)
Local Definition trivial_specs : string -> Sem.spec := fun callee_name =>
  if String.eqb callee_name "pws1Overhead" then
    Sem.Spec (fun _ => True) (fun _ _ => True)
  else if String.eqb callee_name "compressedBound" then
    Sem.Spec (fun _ => True) (fun _ _ => True)
  else
    Sem.no_spec.

(**
  [maxCompressedSizeCore_contract] proves the compressed-size upper bounds, overflow
  rejection, and panic-freedom contract for [maxCompressedSizeCore].
*)
Theorem maxCompressedSizeCore_contract : subject_goal.
Proof.
  assert (Hall :
    (goal_0 /\ goal_1 /\ goal_2 /\ goal_3 /\ goal_4 /\ goal_5 /\ goal_6 /\ goal_7) /\
    goal_8);
    [split | unfold subject_goal; tauto].
  - rh_subject_combine.
    apply (GoEffectsExt.triple_of_vc_x3 _ _ _ rh_specs rh_invariants).
    rh_slices_vc_step.
    all: unfold RocqHopper.Spec.RSE.wrap_u, RocqHopper.Spec.RSE.modulus in *;
      change (2 ^ 64) with 18446744073709551616 in *;
      rewrite ?Z.shiftr_div_pow2 in * by lia;
      change (2 ^ 4) with 16 in *;
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      | H : _ \/ _ |- _ => destruct H
      | H : context [Z.quot 18446744073709551615 2] |- _ =>
          change (Z.quot 18446744073709551615 2) with 9223372036854775807 in H
      | |- context [Z.quot 18446744073709551615 2] =>
          change (Z.quot 18446744073709551615 2) with 9223372036854775807
      end;
      repeat match goal with
      | H : context [Z.quot ?x 16] |- _ => rewrite (Z.quot_div_nonneg x 16) in H by lia
      | |- context [Z.quot ?x 16] => rewrite (Z.quot_div_nonneg x 16) by lia
      end;
      repeat match goal with
      | H : context [?x / 16] |- _ =>
          let Hdm := fresh "Hdm" in let Hmb := fresh "Hmb" in
          match goal with
          | _ : x = 16 * (x / 16) + x mod 16 |- _ => fail 1
          | _ => pose proof (Z.div_mod x 16 ltac:(lia)) as Hdm;
                 pose proof (Z.mod_pos_bound x 16 ltac:(lia)) as Hmb
          end
      | |- context [?x / 16] =>
          let Hdm := fresh "Hdm" in let Hmb := fresh "Hmb" in
          match goal with
          | _ : x = 16 * (x / 16) + x mod 16 |- _ => fail 1
          | _ => pose proof (Z.div_mod x 16 ltac:(lia)) as Hdm;
                 pose proof (Z.mod_pos_bound x 16 ltac:(lia)) as Hmb
          end
      end;
      rh_word_normalize;
      repeat match goal with
      | H : (?x <= 9223372036854775807) -> ?Q |- _ =>
          assert (Hq : Q) by (apply H; lia); clear H
      | H : _ /\ _ |- _ => destruct H
      end;
      repeat match goal with
      | H : context [Z.quot ?x 128] |- _ => rewrite (Z.quot_div_nonneg x 128) in H by lia
      | |- context [Z.quot ?x 128] => rewrite (Z.quot_div_nonneg x 128) by lia
      end;
      repeat match goal with
      | H : context [?x / 128] |- _ =>
          let Hdm := fresh "Hdm" in let Hmb := fresh "Hmb" in
          match goal with
          | _ : x = 128 * (x / 128) + x mod 128 |- _ => fail 1
          | _ => pose proof (Z.div_mod x 128 ltac:(lia)) as Hdm;
                 pose proof (Z.mod_pos_bound x 128 ltac:(lia)) as Hmb
          end
      | |- context [?x / 128] =>
          let Hdm := fresh "Hdm" in let Hmb := fresh "Hmb" in
          match goal with
          | _ : x = 128 * (x / 128) + x mod 128 |- _ => fail 1
          | _ => pose proof (Z.div_mod x 128 ltac:(lia)) as Hdm;
                 pose proof (Z.mod_pos_bound x 128 ltac:(lia)) as Hmb
          end
      end;
      rh_word_normalize;
      repeat match goal with
      | H : context [?x mod 18446744073709551616] |- _ =>
          rewrite (Z.mod_small x 18446744073709551616) in H by lia
      | |- context [?x mod 18446744073709551616] =>
          rewrite (Z.mod_small x 18446744073709551616) by lia
      end;
      try discriminate; try congruence; lia.
  - unfold goal_8, Sem.never_panics.
    apply (GoEffectsExt.nopanic_of_vc_x3 body _ trivial_specs rh_invariants).
    rh_slices_vc_step.
Qed.

(**
  [maxCompressedSizeCore_contract_nostuck] proves progress for [maxCompressedSizeCore]
  on all inputs.
*)
Theorem maxCompressedSizeCore_contract_nostuck : nostuck_goal.
Proof. unfold nostuck_goal. rh_nostuck trivial_specs rh_invariants. Qed.
