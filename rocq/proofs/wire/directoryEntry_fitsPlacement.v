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
From RH.Subjects.proofs.wire.directoryEntry_fitsPlacement Require Import
  directoryEntry_fitsPlacement_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [fitsPlacement_pre] captures the unsigned field bounds on [directoryEntry] required by
  [directoryEntry.fitsPlacement].

  Takes [args] ([E.env]) which maps parameter names to argument values.
*)
Local Definition fitsPlacement_pre (args : E.env) : Prop :=
  True /\
  (0 <= Sem.int args "c.kind" < 256)%Z /\
  (0 <= Sem.int args "c.flags" < 256)%Z /\
  (0 <= Sem.int args "c.id" < 65536)%Z.

(**
  [fitsPlacement_post] combines the ID ordering and frame-bounds clauses guaranteed when
  [directoryEntry.fitsPlacement] returns [true].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [results] ([list Memory.mem_value]) which holds the return value.
*)
Local Definition fitsPlacement_post (args : E.env) (results : list Memory.mem_value) : Prop :=
  (Sem.result_bool results = true ->
   (Sem.int args "c.id" <> 65535)%Z /\
   (RSE.wrap_u 32%Z (Sem.int args "c.id") >= Sem.int args "minimumID")%Z) /\
  (Sem.result_bool results = true ->
   (((Z.land (Sem.int args "c.offset") 7 = 0)%Z /\
     (Sem.int args "c.offset" >= Sem.int args "cursor")%Z) /\
    (Sem.int args "c.offset" <= Sem.int args "bufferLength")%Z) /\
   (Sem.int args "c.byteLength" <= Sem.int args "bufferLength" - Sem.int args "c.offset")%Z).

(**
  [values_match_pair_inv] unpacks [GoEffects.H.values_match] for a two-element result
  list into exact typing facts for both results.

  Takes [firstTy] ([Memory.mem_type]) which is the first expected result type.
  Takes [secondTy] ([Memory.mem_type]) which is the second expected result type.
  Takes [values] ([list Memory.mem_value]) which is the returned result list.
*)
Local Lemma values_match_pair_inv
    (firstTy secondTy : Memory.mem_type)
    (values : list Memory.mem_value) :
  GoEffects.H.values_match values [firstTy; secondTy] = true ->
  exists firstVal secondVal,
    values = [firstVal; secondVal] /\
    Memory.typed firstTy firstVal = true /\
    Memory.typed secondTy secondVal = true.
Proof.
  destruct values as [| firstVal [| secondVal [| extra rest]]];
    intros Hmatch;
    unfold GoEffects.H.values_match in Hmatch;
    try discriminate Hmatch.
  - rewrite Bool.andb_false_r in Hmatch.
    discriminate Hmatch.
  - apply Bool.andb_true_iff in Hmatch.
    destruct Hmatch as [Hfirst Hrest].
    apply Bool.andb_true_iff in Hrest.
    destruct Hrest as [Hsecond _].
    exists firstVal, secondVal.
    repeat split; assumption.
  - rewrite !Bool.andb_false_r in Hmatch.
    discriminate Hmatch.
Qed.

(**
  [align8_props] proves that clearing the low three bits of [cursor + 7] produces an
  8-byte aligned offset in [[cursor, cursor + 8)).

  Takes [cursor] ([Z]) which is the non-negative frame cursor.
*)
Local Lemma align8_props (cursor : Z) :
  0 <= cursor <= 2147483640 ->
  let aligned := Words.normalize Words.Uint64 (Z.ldiff (cursor + 7) 7) in
  Z.land aligned 7 = 0 /\ aligned >= cursor /\ aligned < cursor + 8.
Proof.
  intros Hcursor aligned.
  assert (Hdiv : cursor + 7 = 8 * ((cursor + 7) / 8) + (cursor + 7) mod 8)
    by (apply Z.div_mod; lia).
  assert (Hmod : 0 <= (cursor + 7) mod 8 < 8)
    by (apply Z.mod_pos_bound; lia).
  assert (Hval : aligned = (cursor + 7) / 8 * 8).
  { unfold aligned.
    replace (Z.ldiff (cursor + 7) 7) with (Z.ldiff (cursor + 7) (Z.ones 3)) by reflexivity.
    rewrite Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
    change (2 ^ 3) with 8.
    rewrite rh_normalize_uint64_id by lia.
    reflexivity. }
  rewrite Hval.
  split.
  - replace 7 with (Z.ones 3) by reflexivity.
    rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    rewrite Z.mod_mul by lia.
    reflexivity.
  - split; lia.
Qed.

(**
  [fits_specs] strengthens [rh_specs] with heap preservation ([finalHeap = entryHeap])
  for [validateSectionBoundsCore] so the caller's stack-allocated [directoryEntry]
  remains intact across the call.

  Takes [fnName] ([string]) which identifies the called function.
*)
Local Definition fits_specs (fnName : string) : GoEffects.spec :=
  if String.eqb fnName "validateSectionBoundsCore" then
    GoEffects.HSpec
      (fun _ _ => True)
      (fun args entryHeap results finalHeap =>
         finalHeap = entryHeap /\
         GoEffects.spec_post (rh_specs "validateSectionBoundsCore")
           args entryHeap results finalHeap)
  else
    GoEffects.no_spec.

(**
  [fitsPlacement_all] discharges contract correctness, panic-freedom, and progress for
  [directoryEntry.fitsPlacement] using the verified contract of
  [validateSectionBoundsCore].
*)
Local Lemma fitsPlacement_all :
  Triple.holds Sem.returns body fitsPlacement_pre fitsPlacement_post /\
  Sem.never_panics body fitsPlacement_pre /\
  Sem.never_stuck body fitsPlacement_pre.
Proof.
  eapply (x3_all_of_vc_h body fitsPlacement_pre fitsPlacement_post
            fits_specs (fun _ _ _ => [])).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoStrings3.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| split; [| exact I]].
    + rh_open_entry_fn body exported_entry.
      rh_unpack_pre fitsPlacement_pre.
      repeat first [rh_step_one | rh_step_alloc].
      eapply wp_hcall_user_single.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * rh_step_eval.
      * unfold E.prepare_function.
        cbn [exported_program E.functions H.lookup String.eqb Ascii.eqb Bool.eqb].
        replace (E.function_metadata_valid exported_program _) with true
          by (vm_compute; reflexivity).
        cbn -[H.values_match].
        change (H.values_match [] []) with true.
        cbn -[H.values_match].
        replace (H.values_match _ _) with true
          by (symmetry; rh_values_match_close).
        reflexivity.
      * cbn [GoEffects.arity GoEffects.spec_pre GoEffects.spec_post
             EntryHeap.with_entry fits_specs String.eqb Ascii.eqb Bool.eqb
             E.function_results].
        split; [exact I |].
        intros results nextHeap [-> HcalleePost].
        unfold GoEffects.ret_hyp.
        intros HresMatch.
        destruct (values_match_pair_inv _ _ results HresMatch)
          as (endVal & inBoundsVal & -> & HendTy & HinBoundsTy).
        destruct (EntryHeap.typed_word_inv _ _ HendTy) as [endOffset [-> HendValid]].
        destruct (EntryHeap.typed_bool_inv _ HinBoundsTy) as [inBounds ->].
        apply Words.validb_true_iff in HendValid.
        unfold Words.in_range, Words.lower_bound, Words.upper_bound,
               Words.uint64_modulus in HendValid.
        cbn in HendValid.
        unfold GoEffectsExt.w_results.
        cbn [Nat.leb H.assign_results H.assign_local H.lookup H.update
             String.eqb Ascii.eqb Bool.eqb Memory.value_valid Words.value_validb].
        replace (Words.value_validb (Words.Word Words.Uint64 endOffset)) with true
          by rh_valid_close.
        cbn [GoEffects.on_normal].
        repeat first [rh_step_one | rh_step_alloc].
        all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
                  EntryHeap.with_entry];
          split; [rh_values_match_close |];
          unfold fitsPlacement_post;
          rh_unfold_sem;
          cbn [GoEffects.spec_post GoEffects.Spec GoEffects.int_of GoEffects.bool_of
               Words.value_integer rh_specs H.lookup String.eqb Ascii.eqb Bool.eqb
               nth nth_error] in HcalleePost;
          rh_bool_full;
          split;
          intros Hret;
          try discriminate Hret;
          destruct HcalleePost as (((_ & Halign) & Hbounds) & _);
          destruct (Halign eq_refl) as ((Hmod & Hge) & _);
          destruct (Hbounds eq_refl) as (Hle & Hsub);
          unfold RSE.wrap_u, RSE.modulus;
          rewrite ?Z.mod_small by lia;
          repeat split;
          try assumption;
          lia.
    + rh_open_entry_fn body exported_entry.
      repeat first [rh_step_one | rh_step_alloc].
      all: unfold fits_specs, rh_specs, GoStrings3.Spec;
        cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post GoEffects.Spec
             EntryHeap.with_entry String.eqb Ascii.eqb Bool.eqb];
        split; [rh_values_match_close |];
        split; [reflexivity |];
        rh_unfold_sem;
        rh_bool_full;
        split;
          [split; [split; [exact I |] |] |];
        intros Hres;
        try discriminate Hres;
        repeat split;
        try lia;
        match goal with
        | H : ?y = Words.normalize Words.Uint64 (Z.ldiff (?x + 7) 7) |- _ =>
            destruct (align8_props x ltac:(lia)) as (Hmod & Hge & Hlt);
            rewrite H;
            try exact Hmod;
            lia
        | H : Words.normalize Words.Uint64 (Z.ldiff (?x + 7) 7) = ?y |- _ =>
            destruct (align8_props x ltac:(lia)) as (Hmod & Hge & Hlt);
            rewrite <- H;
            try exact Hmod;
            lia
        end.
Qed.

(**
  [directoryEntry_fitsPlacement_contract] establishes the full contract for
  [wire.directoryEntry.fitsPlacement], including panic-freedom.
*)
Theorem directoryEntry_fitsPlacement_contract : subject_goal.
Proof.
  destruct fitsPlacement_all as (Hholds & Hnopanic & _).
  split; [| split].
  - intros args results Hpre Hrun.
    exact (proj1 (Hholds args results Hpre Hrun)).
  - intros args results Hpre Hrun.
    exact (proj2 (Hholds args results Hpre Hrun)).
  - exact Hnopanic.
Qed.

(**
  [directoryEntry_fitsPlacement_contract_nostuck] establishes progress for
  [wire.directoryEntry.fitsPlacement].
*)
Theorem directoryEntry_fitsPlacement_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 fitsPlacement_all)).
Qed.
