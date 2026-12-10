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
From RH.Subjects.proofs.wire.IsCanonicalF64Bits Require Import
  IsCanonicalF64Bits_contract_subject.

Open Scope string_scope.
Open Scope Z_scope.

(**
  [trivial_specs] supplies a trivial specification for [canonicalF64Raw] so the no-panic
  and no-stuck proofs can discharge calls without inspecting its body.

  Takes [function_id] ([string]) which is the callee name queried by the checker.
*)
Local Definition trivial_specs (function_id : string) : Sem.spec :=
  if String.eqb function_id "canonicalF64Raw" then
    Sem.Spec (fun _ => True) (fun _ _ => True)
  else
    Sem.no_spec.

(**
  [IsCanonicalF64Bits_contract] proves the contract goals and panic freedom for
  [IsCanonicalF64Bits].
*)
Theorem IsCanonicalF64Bits_contract : subject_goal.
Proof.
  assert (Hgoals : (goal_0 /\ goal_1 /\ goal_2 /\ goal_3) /\ goal_4).
  - split.
    + rh_subject_vc rh_specs rh_invariants.
      all:
        repeat match goal with
        | Hneg : 9223372036854775808 = 9223372036854775808 -> _ |- _ =>
            specialize (Hneg eq_refl)
        | Hnan : Z.land 9221120237041090560 _ = _ /\
                 Z.land 9221120237041090560 _ <> 0 -> ?Q |- _ =>
            assert (Hres : Q);
              [ apply Hnan;
                split; vm_compute; lia
              |];
            clear Hnan
        | Hzero : 0 <> 9223372036854775808 /\ _ -> ?Q |- _ =>
            assert (Hres : Q);
              [ apply Hzero;
                split; [lia | right; reflexivity]
              |];
            clear Hzero
        | Himp : Z.land ?bits ?exp_mask = ?exp_mask /\
                 Z.land ?bits ?frac_mask <> 0 -> ?Q,
          Hexp : Z.land ?bits ?exp_mask = ?exp_mask,
          Hfrac : Z.land ?bits ?frac_mask <> 0 |- _ =>
            assert (Hres : Q) by (apply Himp; split; assumption);
            clear Himp
        | Heq : ?bits = 9223372036854775808 |- _ =>
            subst bits;
            try (exfalso; vm_compute in *; lia)
        | Hor : _ \/ _ |- _ =>
            destruct Hor
        end;
        try (split; intro);
        try congruence;
        lia.
    + unfold goal_4.
      rh_nopanic trivial_specs rh_invariants.
  - unfold subject_goal.
    tauto.
Qed.

(**
  [IsCanonicalF64Bits_contract_nostuck] proves that [IsCanonicalF64Bits] never gets
  stuck under its contract preconditions.
*)
Theorem IsCanonicalF64Bits_contract_nostuck : nostuck_goal.
Proof.
  rh_subject_nostuck trivial_specs rh_invariants.
Qed.
