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
From RocqHopper.Spec Require Import Triple RSE Tactics.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll WireStep.
From RH.Subjects.proofs.wire.StringBytesAtFlags Require Import
  StringBytesAtFlags_contract_subject.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [flags_pre] captures the flag byte bounds and slab byte-slice registration
  required by [StringBytesAtFlags].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the string slab bytes.
*)
Local Definition flags_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  (0 <= Sem.int args "flags" < 256)%Z /\
  Sem.slice_reg heap args "section" /\
  RecordValues.slice_register heap args "section" /\
  Sem.slice_in heap args "section" 0 256.

(**
  [flags_post] states that [StringBytesAtFlags] always returns a
  capacity-clamped slice, accepts zero as an empty string, and rejects
  out-of-range references.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the returned slice
  and validity flag.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition flags_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  (RSE.capacity (Sem.result_seq_at 0 results) =
   RSE.length (Sem.result_seq_at 0 results))%Z /\
  ((Sem.int args "reference" = 0)%Z ->
   (RSE.length (Sem.result_seq_at 0 results) = 0)%Z /\
   Sem.result_bool_at 1 results = true) /\
  ((Sem.int args "reference" > Sem.int args "count")%Z ->
   (RSE.length (Sem.result_seq_at 0 results) = 0)%Z /\
   ~ Sem.result_bool_at 1 results = true).

(**
  [callee_pre] captures the slab byte-slice registration expected by
  [StringBytesAt] and [StringBytesAt16].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the slab bytes.
*)
Local Definition callee_pre (args : E.env) (heap : Memory.heap) : Prop :=
  Sem.slice_reg heap args "section" /\
  Sem.slice_in heap args "section" 0 256.

(**
  [callee_post] summarises the return shape and boundary cases shared by
  [StringBytesAt] and [StringBytesAt16].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the returned slice
  and validity flag.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition callee_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  exists sliceVal okVal,
    results = [sliceVal; Memory.Leaf (Core.VBool okVal)] /\
    (sliceVal = Memory.InterfaceValue None \/
     exists backing offset length capacity,
       sliceVal = SliceOps.value_of (SliceOps.Hdr (Some backing) offset length capacity) /\
       length = capacity) /\
    ((Sem.int args "reference" = 0)%Z ->
     sliceVal = Memory.InterfaceValue None /\ okVal = true) /\
    ((Sem.int args "reference" > Sem.int args "count")%Z ->
     sliceVal = Memory.InterfaceValue None /\ okVal = false).

(**
  [flags_specs] assigns [callee_pre] and [callee_post] to both slab lookup
  callees dispatched by [StringBytesAtFlags].

  Takes [fnName] ([string]) which identifies the called function.
*)
Local Definition flags_specs (fnName : string) : GoEffects.spec :=
  if String.eqb fnName "StringBytesAt16" then
    GoEffects.HSpec callee_pre callee_post
  else if String.eqb fnName "StringBytesAt" then
    GoEffects.HSpec callee_pre callee_post
  else
    GoEffects.no_spec.

(**
  [hdr_opt_value_of] recovers the header fields of a non-nil slice header
  built with [SliceOps.value_of].

  Takes [backing] ([nat]) which is the backing block identifier.
  Takes [offset] ([nat]) which is the slice start offset.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
*)
Local Lemma hdr_opt_value_of (backing offset length capacity : nat) :
  (length <= capacity)%nat ->
  Z.of_nat capacity < Core.int64_half ->
  SliceOps.hdr_opt (SliceOps.value_of (SliceOps.Hdr (Some backing) offset length capacity)) =
  Some (backing, offset, length, capacity).
Proof.
  intros Hle Hlt.
  unfold SliceOps.value_of, SliceOps.hdr_opt.
  cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
  assert (Hlength_le_capacity : (Z.of_nat length <=? Z.of_nat capacity) = true)
    by (apply Z.leb_le; lia).
  assert (Hcapacity_bound : (Z.of_nat capacity <? Core.int64_half) = true)
    by (apply Z.ltb_lt; exact Hlt).
  rewrite String.eqb_refl, Hlength_le_capacity, Hcapacity_bound.
  reflexivity.
Qed.

(**
  [contents_app_empty] proves that appending an empty slice block yields an
  empty backing list at the new block index.

  Takes [heap] ([Memory.heap]) which is the heap before allocation.
*)
Local Lemma contents_app_empty (heap : Memory.heap) :
  SliceOps.contents (heap ++ [SliceOps.block []])%list (Some (List.length heap)) = [].
Proof.
  unfold SliceOps.contents.
  rewrite nth_error_app2, Nat.sub_diag by lia.
  reflexivity.
Qed.

(**
  [prove_callee_vc] discharges the verification condition for [StringBytesAt] or
  [StringBytesAt16] against its entry-heap contract in [flags_specs].
*)
Local Ltac prove_callee_vc :=
  unfold flags_specs, callee_pre, callee_post;
  rh_open_entry_fn body exported_entry;
  rh_split_slice_reg;
  repeat (rh_step_one;
          try match goal with
          | H : context [Words.normalize Words.Uint32 (?w - 1)] |- _ =>
              rewrite (norm_u32_sub1 w ltac:(lia)) in *;
              destruct (Z.eqb_spec w 0);
              try rh_step_prune
          end);
  try (exfalso;
       repeat match goal with
       | H : context [Words.normalize Words.Uint32 (?w - 1)] |- _ =>
           rewrite (norm_u32_sub1 w ltac:(lia)) in H;
           destruct (Z.eqb_spec w 0)
       end;
       rh_bool_full;
       rh_step_bounds;
       lia);
  cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
       EntryHeap.with_entry flags_specs String.eqb Ascii.eqb Bool.eqb];
  (split; [rh_values_match_close |]);
  (eexists _, _; split; [reflexivity |]);
  rh_unfold_sem;
  rh_slice_bounds;
  rh_bool_full;
  rh_step_bounds;
  repeat match goal with
  | H : context [Words.normalize Words.Uint32 (?w - 1)] |- _ =>
      rewrite (norm_u32_sub1 w ltac:(lia)) in H;
      destruct (Z.eqb_spec w 0)
  end;
  try lia;
  repeat split;
  try (left; reflexivity);
  try (right;
       eexists _, _, _, _;
       split; [reflexivity | lia]);
  unfold not in *;
  intros;
  rh_bool_full;
  try (exfalso; lia);
  try tauto;
  split;
  reflexivity.

(**
  [step_user_call] steps a single user function call in [StringBytesAtFlags] through
  [wp_hcall_user_single] using [flags_specs].
*)
Local Ltac step_user_call :=
  eapply wp_hcall_user_single;
  [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb];
    reflexivity
  | cbn [StringOps3.string_call StringOps3.intrinsic String.eqb Ascii.eqb Bool.eqb];
    reflexivity
  | cbn [StringOps2.string_call StringOps2.intrinsic String.eqb Ascii.eqb Bool.eqb];
    reflexivity
  | cbn [StringOps.string_call StringOps.intrinsic String.eqb Ascii.eqb Bool.eqb];
    reflexivity
  | rh_step_eval
  | unfold E.prepare_function, body, GoSlices.mk_func, exported_program;
    cbn [GoEffects.program E.functions H.lookup String.eqb Ascii.eqb Bool.eqb];
    match goal with
    | |- context [E.function_metadata_valid ?p ?f] =>
        replace (E.function_metadata_valid p f) with true by (vm_compute; reflexivity)
    end;
    cbn -[H.values_match SliceOps.value_of];
    change (H.values_match [] []) with true;
    cbn -[H.values_match SliceOps.value_of];
    match goal with
    | |- context [H.values_match ?vs ?ts] =>
        replace (H.values_match vs ts) with true by (symmetry; rh_values_match_close)
    end;
    cbn -[SliceOps.value_of];
    reflexivity
  | unfold EntryHeap.with_entry, body, GoSlices.mk_func, flags_specs;
    cbn [GoEffects.arity E.function_results List.length Nat.eqb GoEffects.entry
         GoEffects.spec_pre GoEffects.spec_post];
    repeat match goal with
    | |- context [String.eqb ?s1 ?s2] =>
        let r := eval vm_compute in (String.eqb s1 s2) in
        replace (String.eqb s1 s2) with r by (vm_compute; reflexivity)
    end;
    cbn [GoEffects.spec_pre GoEffects.spec_post];
    split;
    [ unfold callee_pre, Sem.slice_reg, Sem.slice_in, GoSlices.slice_reg, GoSlices.slice_in,
             SliceOps.hok, SliceOps.hin;
      cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
      first
      [ solve [ rewrite !hdr_opt_value_of by (unfold Core.int64_half in *; lia);
                repeat split; try assumption; try lia ]
      | solve [ rewrite !hdr_opt_value_of by (unfold Core.int64_half in *; lia);
                rewrite contents_app_empty;
                repeat split; try lia; constructor ]
      | solve [ match goal with
                | Hhdr : SliceOps.hdr_opt ?v = Some _ |- context [SliceOps.hdr_opt ?v] =>
                    rewrite !Hhdr; repeat split; try assumption; try lia
                end ]
      | solve [ cbn [SliceOps.hdr_opt]; repeat split; try reflexivity; try exact I ]
      | match goal with |- ?g => fail 100 "CALLEE_PRE_GOAL:" g end ]
    | intros rets nextHeap Hpost;
      unfold GoEffects.ret_hyp;
      intros Hmatch;
      destruct Hpost as (r0 & b1 & -> & Hr0 & Hz & Hgt);
      match type of Hmatch with
      | H.values_match (?v0 :: ?vs') (?t0 :: ?ts') = true =>
          change ((Memory.typed t0 v0 && H.values_match vs' ts')%bool = true) in Hmatch
      end;
      cbn [GoEffectsExt.w_results Nat.leb] in *;
      apply Bool.andb_true_iff in Hmatch;
      destruct Hmatch as [Htr0 _];
      erewrite assign_results_two by rh_step_assign_local;
      cbn [GoEffects.on_normal];
      destruct Hr0 as [-> | (rb & ro & rl & rc & -> & Hrlc)];
      repeat rh_step_one ] ].

(**
  [flags_all] discharges contract correctness, panic-freedom, and progress
  for [StringBytesAtFlags] in a single [EntryHeap] pass.
*)
Local Lemma flags_all :
  EntryHeap.holds body flags_pre flags_post /\
  EntryHeap.never_panics body flags_pre /\
  EntryHeap.never_stuck body flags_pre.
Proof.
  eapply (entry_all_of_vc body flags_pre flags_post flags_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| split; [| split; [| exact I]]].
    + rh_open_entry_fn body exported_entry.
      rh_unpack_pre flags_pre.
      rh_split_slice_reg.
      all: repeat first [rh_step_one | rh_step_str3 | rh_step_alloc].
      all: step_user_call.
      all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
                EntryHeap.with_entry];
        split; [rh_values_match_close |];
        unfold flags_post;
        rh_unfold_sem;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb GoEffects.int_of Words.value_integer] in *;
        rewrite ?length_frozen, ?capacity_frozen, ?length_nil_seq, ?capacity_nil_seq;
        repeat match goal with
        | H : ?x = ?y |- context [(?y - ?x)%nat] =>
            rewrite H
        end;
        rewrite ?Nat.sub_diag;
        unfold SliceOps.segment;
        cbn [firstn List.length];
        repeat split;
        unfold not in *;
        intros;
        rh_bool_full;
        try congruence;
        try lia;
        try tauto;
        try match goal with
        | H : ?P -> _ /\ _ |- _ =>
            destruct (H ltac:(lia)) as [Heq Hb];
            try discriminate Heq;
            try congruence
        end.
    + prove_callee_vc.
    + prove_callee_vc.
Qed.

(**
  [StringBytesAtFlags_contract] establishes the full contract for
  [wire.StringBytesAtFlags], including panic-freedom.
*)
Theorem StringBytesAtFlags_contract : subject_goal.
Proof.
  destruct flags_all as (Hholds & Hnopanic & _).
  split; [| split; [| split]].
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (proj2 (Hholds args heap results finalHeap Hpre Hrun))).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj2 (proj2 (Hholds args heap results finalHeap Hpre Hrun))).
  - exact Hnopanic.
Qed.

(**
  [StringBytesAtFlags_contract_nostuck] establishes progress for
  [wire.StringBytesAtFlags].
*)
Theorem StringBytesAtFlags_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 flags_all)).
Qed.
