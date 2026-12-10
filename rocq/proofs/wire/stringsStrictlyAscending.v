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

From Stdlib Require Import ZArith String Bool List Lia.
From RocqHopper.Spec Require Import RSE.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll.
From RH.Subjects.proofs.wire.stringsStrictlyAscending Require Import
  stringsStrictlyAscending_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [asc_pre] states the entry precondition of [stringsStrictlyAscending]: both input
  strings are non-empty and their cached first bytes match index zero and lie in the
  unsigned byte range.

  Takes [args] ([GoEffects.args]) which is the entry argument environment.
*)
Local Definition asc_pre (args : GoEffects.args) : Prop :=
  True /\
  ((((RSE.length (Sem.seq args "previous") > 0 /\
      RSE.length (Sem.seq args "current") > 0) /\
     Sem.int args "previousFirstByte" = RSE.index (Sem.seq args "previous") 0) /\
    Sem.int args "currentFirstByte" = RSE.index (Sem.seq args "current") 0) /\
   (0 <= Sem.int args "previousFirstByte" < 256) /\
   (0 <= Sem.int args "currentFirstByte" < 256)).

(**
  [lex_ltb_irrefl] proves that lexicographic byte comparison is irreflexive.

  Takes [bytes] ([list Z]) which is the byte list compared against itself.
*)
Local Lemma lex_ltb_irrefl (bytes : list Z) : RSE.lex_ltb bytes bytes = false.
Proof.
  induction bytes as [| byte rest IH].
  - reflexivity.
  - cbn.
    rewrite Z.ltb_irrefl, IH.
    reflexivity.
Qed.

(**
  [asc_all] discharges strict byte-order comparison, irreflexivity, panic-freedom, and
  progress for [stringsStrictlyAscending] in a single pass.
*)
Local Lemma asc_all : (goal_0 /\ goal_1) /\ goal_2 /\ nostuck_goal.
Proof.
  assert (Hboth :
    Triple.holds GoEffectsExt.returns_x3 body asc_pre
      (fun args results =>
        (Sem.int args "previousFirstByte" <> Sem.int args "currentFirstByte" ->
          Sem.result_bool results = true <->
          Sem.int args "previousFirstByte" < Sem.int args "currentFirstByte") /\
        (RSE.seq_eq (Sem.seq args "previous") (Sem.seq args "current") ->
          ~ Sem.result_bool results = true)) /\
    GoEffectsExt.never_panics_x3 body asc_pre /\
    GoEffectsExt.never_stuck_x3 body asc_pre).
  - apply (x3_all_of_vc body _ _ rh_specs rh_invariants);
      [vm_compute; reflexivity |].
    unfold asc_pre.
    cbn -[GoEffectsExt.wp Core.normalize64 Words.normalize
          Z.shiftl Z.shiftr Z.land Z.lor Z.lxor Z.ldiff Z.lnot].
    rh_fx_unfold_vc.
    autounfold with rh_unfold in *.
    rh_fx_reduce_vc.
    repeat (rh_fx_step_lean_with rh_fx_strings3).
    rh_subject_vc_clean.
    all: repeat match goal with
    | Hseq : RSE.seq_eq (RSE.of_list (map _ (list_ascii_of_string ?lhs)))
                        (RSE.of_list (map _ (list_ascii_of_string ?rhs))) |- _ =>
        apply GoEffects.eqb_bytes_seq_eq in Hseq;
        apply String.eqb_eq in Hseq;
        rewrite Hseq in *;
        clear Hseq
    end.
    all: rewrite ?lex_ltb_irrefl in *.
    all: cbn in *.
    all: rh_bool_to_prop.
    all: try congruence.
    all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [stringsStrictlyAscending_contract] proves the strict lexicographic ordering and
  panic-freedom contract for [stringsStrictlyAscending].
*)
Theorem stringsStrictlyAscending_contract : subject_goal.
Proof.
  destruct asc_all as ((Hfirst_byte & Hirrefl) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [stringsStrictlyAscending_contract_nostuck] proves progress for
  [stringsStrictlyAscending] on all valid inputs.
*)
Theorem stringsStrictlyAscending_contract_nostuck : nostuck_goal.
Proof. exact (proj2 (proj2 asc_all)). Qed.
