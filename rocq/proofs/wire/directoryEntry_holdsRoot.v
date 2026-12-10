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

From Stdlib Require Import ZArith String List Bool Lia.
From RocqHopper.Spec Require Import Triple RSE Tactics.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll WireStep.
From RH.Subjects.proofs.wire.directoryEntry_holdsRoot Require Import
  directoryEntry_holdsRoot_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [holdsRoot_pre] captures the unsigned field bounds on [directoryEntry] and [rootID]
  required by [directoryEntry.holdsRoot].

  Takes [args] ([E.env]) which maps parameter names to argument values.
*)
Local Definition holdsRoot_pre (args : E.env) : Prop :=
  True /\
  (0 <= Sem.int args "c.kind" < 256)%Z /\
  (0 <= Sem.int args "c.flags" < 256)%Z /\
  (0 <= Sem.int args "c.id" < 65536)%Z /\
  (0 <= Sem.int args "rootID" < 65536)%Z.

(**
  [holdsRoot_post] states that [directoryEntry.holdsRoot] returns [true] if and only if
  [c.id = rootID], [c.kind = SectionKindRecordTable], and [c.recordCount > 0].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [results] ([list Memory.mem_value]) which holds the return value.
*)
Local Definition holdsRoot_post (args : E.env) (results : list Memory.mem_value) : Prop :=
  Sem.result_bool results = true <->
  ((Sem.int args "c.id" = Sem.int args "rootID")%Z /\
   (Sem.int args "c.kind" = 1)%Z) /\
  (Sem.int args "c.recordCount" > 0)%Z.

(**
  [holdsRoot_all] discharges contract correctness, panic-freedom, and progress for
  [directoryEntry.holdsRoot] in a single [GoEffectsExt.wp] pass at level [3].
*)
Local Lemma holdsRoot_all :
  Triple.holds Sem.returns body holdsRoot_pre holdsRoot_post /\
  Sem.never_panics body holdsRoot_pre /\
  Sem.never_stuck body holdsRoot_pre.
Proof.
  eapply (x3_all_of_vc body holdsRoot_pre holdsRoot_post rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc, body, GoStrings3.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn0 body exported_entry.
    repeat first [rh_step_one | rh_step_alloc].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              GoEffects.with_entry];
      split; [rh_values_match_close |];
      unfold holdsRoot_post;
      rh_unfold_sem;
      split;
      intros Hgoal;
      rh_bool_full;
      try discriminate Hgoal;
      repeat match goal with H : _ /\ _ |- _ => destruct H end;
      repeat split;
      try reflexivity;
      lia.
Qed.

(**
  [directoryEntry_holdsRoot_contract] establishes the full contract for
  [wire.directoryEntry.holdsRoot], including panic-freedom.
*)
Theorem directoryEntry_holdsRoot_contract : subject_goal.
Proof.
  destruct holdsRoot_all as (Hholds & Hnopanic & _).
  split;
    assumption.
Qed.

(**
  [directoryEntry_holdsRoot_contract_nostuck] establishes progress for
  [wire.directoryEntry.holdsRoot].
*)
Theorem directoryEntry_holdsRoot_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 holdsRoot_all)).
Qed.
