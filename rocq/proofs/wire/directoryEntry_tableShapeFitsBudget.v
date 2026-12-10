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
From RH.Subjects.proofs.wire.directoryEntry_tableShapeFitsBudget Require Import
  directoryEntry_tableShapeFitsBudget_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [tableShapeFits_pre] captures the record budget ordering and unsigned field bounds
  required by [directoryEntry.tableShapeFitsBudget].

  Takes [args] ([E.env]) which maps parameter names to argument values.
*)
Local Definition tableShapeFits_pre (args : E.env) : Prop :=
  True /\
  (Sem.int args "totalRecords" <= Sem.int args "maxRecordsTotal")%Z /\
  (0 <= Sem.int args "c.kind" < 256)%Z /\
  (0 <= Sem.int args "c.flags" < 256)%Z /\
  (0 <= Sem.int args "c.id" < 65536)%Z.

(**
  [tableShapeFits_post] states that returning [true] establishes a schema section ID,
  positive stride within [maxRecordStride], exact byte length product, and remaining
  record budget fit.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [results] ([list Memory.mem_value]) which holds the return value.
*)
Local Definition tableShapeFits_post
    (args : E.env)
    (results : list Memory.mem_value) : Prop :=
  (Sem.result_bool results = true ->
   ((Sem.int args "c.id" >= 2)%Z /\ (Sem.int args "c.recordStride" > 0)%Z) /\
   (Sem.int args "c.recordStride" <= Sem.int args "maxRecordStride")%Z) /\
  (Sem.result_bool results = true ->
   (RSE.wrap_u 64%Z (Sem.int args "c.recordCount") *
    RSE.wrap_u 64%Z (Sem.int args "c.recordStride") =
    Sem.int args "c.byteLength")%Z /\
   (RSE.wrap_u 64%Z (Sem.int args "c.recordCount") <=
    Sem.int args "maxRecordsTotal" - Sem.int args "totalRecords")%Z).

(**
  [tableShapeFits_all] discharges contract correctness, panic-freedom, and progress for
  [directoryEntry.tableShapeFitsBudget] in a single pass.
*)
Local Lemma tableShapeFits_all :
  Triple.holds Sem.returns body tableShapeFits_pre tableShapeFits_post /\
  Sem.never_panics body tableShapeFits_pre /\
  Sem.never_stuck body tableShapeFits_pre.
Proof.
  eapply (x3_all_of_vc body tableShapeFits_pre tableShapeFits_post
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc, body, GoStrings3.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn0 body exported_entry.
    rh_unpack_pre tableShapeFits_pre.
    repeat first [rh_step_one | rh_step_alloc].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              GoEffects.with_entry];
      split; [rh_values_match_close |];
      unfold tableShapeFits_post;
      rh_unfold_sem;
      rh_bool_full;
      split;
      intros Hret;
      try discriminate Hret;
      repeat match goal with
      | H : context [Words.normalize Words.Uint32 (?x - 1)] |- _ =>
          rewrite (norm_u32_sub1 x ltac:(lia)) in H;
          destruct (Z.eqb_spec x 0)
      | H : context [Words.normalize Words.Uint64 (?x * ?y)] |- _ =>
          rewrite (rh_normalize_uint64_id (x * y)) in H
            by (unfold Words.uint64_modulus; nia)
      end;
      try lia;
      rewrite !rh_wrap_u64_id by lia;
      repeat split;
      try lia;
      nia.
Qed.

(**
  [directoryEntry_tableShapeFitsBudget_contract] establishes the full contract for
  [wire.directoryEntry.tableShapeFitsBudget], including panic-freedom.
*)
Theorem directoryEntry_tableShapeFitsBudget_contract : subject_goal.
Proof.
  destruct tableShapeFits_all as (Hholds & Hnopanic & _).
  split; [| split].
  - intros args results Hpre Hrun.
    exact (proj1 (Hholds args results Hpre Hrun)).
  - intros args results Hpre Hrun.
    exact (proj2 (Hholds args results Hpre Hrun)).
  - exact Hnopanic.
Qed.

(**
  [directoryEntry_tableShapeFitsBudget_contract_nostuck] establishes progress for
  [wire.directoryEntry.tableShapeFitsBudget].
*)
Theorem directoryEntry_tableShapeFitsBudget_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 tableShapeFits_all)).
Qed.
