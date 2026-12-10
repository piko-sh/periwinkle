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
From RH.Subjects.proofs.wire.validateStringRef Require Import
  validateStringRef_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [stringRef_pre] captures the [seen] bitset slice registration required by
  [validateStringRef].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the [seen] bitset slice.
*)
Local Definition stringRef_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  Sem.vslice_reg heap args "seen" /\
  EntryHeap.value_slice heap args "seen" (Memory.zero (Memory.Word Words.Uint64)).

(**
  [stringRef_post] states that [validateStringRef] returns [nil] when [reference <=
  stringCount] and a non-nil error otherwise.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the returned error.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition stringRef_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  ((Sem.int args "reference" <= Sem.int args "stringCount")%Z ->
   Sem.result_int results = 0%Z) /\
  ((Sem.int args "reference" > Sem.int args "stringCount")%Z ->
   Sem.result_int results <> 0%Z).

(**
  [stringRef_all] discharges contract correctness, panic-freedom, and progress for
  [validateStringRef] in a single [EntryHeap] pass.
*)
Local Lemma stringRef_all :
  EntryHeap.holds body stringRef_pre stringRef_post /\
  EntryHeap.never_panics body stringRef_pre /\
  EntryHeap.never_stuck body stringRef_pre.
Proof.
  eapply (entry_all_of_vc body stringRef_pre stringRef_post
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre stringRef_pre.
    rh_split_vslice_reg.
    all: repeat first [rh_step_one | rh_step_alloc].
    2: eapply wp_hnumeric_single;
       [ rh_step_eval
       | unfold Numeric.eval, Numeric.lift_word, Numeric.integer;
         cbn -[Words.value_validb Operations.shift Z.land Z.shiftr Z.shiftl Words.normalize];
         rh_step_bounds;
         replace (Words.value_validb (Words.Word Words.Uint32 (Z.land w0 63))) with true
           by rh_valid_close;
         cbn -[Operations.shift Z.land Z.shiftr Z.shiftl Words.normalize];
         rewrite shift_nonneg_left by (try (vm_compute; reflexivity); lia);
         unfold Words.of_Z;
         cbn [Words.value_kind Words.value_integer];
         rh_norm_goal;
         reflexivity
       | rh_step_assign_local
       | cbn [GoEffects.on_normal];
         repeat first [rh_step_one | rh_step_alloc] ].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold stringRef_post;
      rh_unfold_sem;
      rh_bool_full;
      split;
      intros Hgoal;
      lia.
Qed.

(**
  [validateStringRef_contract] establishes the full contract for
  [wire.validateStringRef], including panic-freedom.
*)
Theorem validateStringRef_contract : subject_goal.
Proof.
  destruct stringRef_all as (Hholds & Hnopanic & _).
  split; [| split].
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj2 (Hholds args heap results finalHeap Hpre Hrun)).
  - exact Hnopanic.
Qed.

(**
  [validateStringRef_contract_nostuck] establishes progress for
  [wire.validateStringRef].
*)
Theorem validateStringRef_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 stringRef_all)).
Qed.
