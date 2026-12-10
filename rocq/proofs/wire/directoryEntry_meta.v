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
From RocqHopper.Profiles.Go Require Import RecordValues.
From Proofs.proofs.lib Require Import EntryHeapAll WireStep.
From RH.Subjects.proofs.wire.directoryEntry_meta Require Import
  directoryEntry_meta_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [meta_pre] captures the unsigned field bounds on [directoryEntry] required by
  [directoryEntry.meta].

  Takes [args] ([E.env]) which maps parameter names to argument values.
*)
Local Definition meta_pre (args : E.env) : Prop :=
  True /\
  (0 <= Sem.int args "c.kind" < 256)%Z /\
  (0 <= Sem.int args "c.flags" < 256)%Z /\
  (0 <= Sem.int args "c.id" < 65536)%Z.

(**
  [meta_post] states that [directoryEntry.meta] sets [Present = true] and preserves
  [Count], [Stride], and [Flags].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [results] ([list Memory.mem_value]) which holds the returned struct.
*)
Local Definition meta_post (args : E.env) (results : list Memory.mem_value) : Prop :=
  (((match RecordValues.truth (RecordValues.read ["Present"] (nth_error results 0)) with
     | Some present => present = true
     | None => False
     end) /\
    (match RecordValues.integer (RecordValues.read ["Count"] (nth_error results 0)) with
     | Some count => (count = Sem.int args "c.recordCount")%Z
     | None => False
     end)) /\
   (match RecordValues.integer (RecordValues.read ["Stride"] (nth_error results 0)) with
    | Some stride => (stride = Sem.int args "c.recordStride")%Z
    | None => False
    end)) /\
  (match RecordValues.integer (RecordValues.read ["Flags"] (nth_error results 0)) with
   | Some flags => (flags = Sem.int args "c.flags")%Z
   | None => False
   end).

(**
  [meta_all] discharges contract correctness, panic-freedom, and progress for
  [directoryEntry.meta] in a single [GoEffectsExt.wp] pass.
*)
Local Lemma meta_all :
  Triple.holds Sem.returns body meta_pre meta_post /\
  Sem.never_panics body meta_pre /\
  Sem.never_stuck body meta_pre.
Proof.
  eapply (x3_all_of_vc body meta_pre meta_post rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc, body, GoStrings3.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn0 body exported_entry.
    repeat first [rh_step_one | rh_step_alloc].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              GoEffects.with_entry];
      split; [rh_values_match_close |];
      unfold meta_post;
      rh_unfold_sem;
      cbn [RecordValues.read RecordValues.truth RecordValues.integer
           Memory.field_read String.eqb Ascii.eqb Bool.eqb Words.value_integer];
      repeat split;
      reflexivity.
Qed.

(**
  [directoryEntry_meta_contract] establishes the full contract for
  [wire.directoryEntry.meta], including panic-freedom.
*)
Theorem directoryEntry_meta_contract : subject_goal.
Proof.
  destruct meta_all as (Hholds & Hnopanic & _).
  split;
    assumption.
Qed.

(**
  [directoryEntry_meta_contract_nostuck] establishes progress for
  [wire.directoryEntry.meta].
*)
Theorem directoryEntry_meta_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 meta_all)).
Qed.
