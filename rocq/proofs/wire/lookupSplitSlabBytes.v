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
From RocqHopper.RH Require Import ApiV2Slices.
From RH.Subjects.proofs.wire.lookupSplitSlabBytes Require Import
  lookupSplitSlabBytes_contract_subject.
From Proofs.proofs.wire Require Import SearchHelpers SearchCore SearchStep.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [lookup_split_pre] states the entry precondition for [lookupSplitSlabBytes],
  requiring registered byte slices for [offsets] and [data].

  Takes [args] ([Sem.args]) which maps parameter names to entry values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
*)
Local Definition lookup_split_pre (args : Sem.args) (heap : Memory.heap) : Prop :=
  True /\
  Sem.slice_reg heap args "offsets" /\
  RecordValues.slice_register heap args "offsets" /\
  Sem.slice_in heap args "offsets" 0 256 /\
  Sem.slice_reg heap args "data" /\
  RecordValues.slice_register heap args "data" /\
  Sem.slice_in heap args "data" 0 256.

(**
  [lookup_split_post] states that [lookupSplitSlabBytes] returns a slice whose
  capacity equals its length and returns an empty slice when [reference] is
  zero or exceeds [count].

  Takes [args] ([Sem.args]) which maps parameter names to entry values.
  Takes [_] ([Memory.heap]) which is the unused entry heap.
  Takes [result] ([Sem.result]) which holds the returned slice value.
  Takes [_] ([Memory.heap]) which is the unused exit heap.
*)
Local Definition lookup_split_post
    (args : Sem.args) (_ : Memory.heap) (result : Sem.result) (_ : Memory.heap) : Prop :=
  RSE.capacity (Sem.result_seq result) = RSE.length (Sem.result_seq result) /\
  (Sem.int args "reference" = 0 \/ Sem.int args "reference" > Sem.int args "count" ->
   RSE.length (Sem.result_seq result) = 0).

(**
  [step_lookup_split] advances one straight-line statement, freeze call, or
  return inside [lookupSplitSlabBytes].
*)
Local Ltac step_lookup_split :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HCall [_] "#slice.freeze" _) _) _ _ _ _ =>
      in_seq ltac:(
        cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
             H.lookup String.eqb Ascii.eqb Bool.eqb];
        unfold GoEffectsExt.swp5;
        intro;
        cbn [SliceOps.eval SliceOps.hdr_raw GoEffectsExt.w_results Nat.leb
             StringOps4.assign_results StringOps4.assign_local
             H.lookup H.update String.eqb Ascii.eqb Bool.eqb Memory.value_valid];
        norm_w;
        cbn [GoEffects.on_normal])
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HReturn _) _) _ _ _ _ =>
      apply wp_hseq_step;
      apply wp_hreturn_step;
      cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb
           GoEffects.ret_post GoEffects.arity GoEffects.spec_post
           Memory.typed andb];
      unfold H.values_match, lookup_split_post;
      cbn [andb];
      try rewrite SliceOps.frozen_typed
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HReturn _) _ _ _ _ =>
      apply wp_hreturn_step;
      cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb
           GoEffects.ret_post GoEffects.arity GoEffects.spec_post
           Memory.typed andb];
      unfold H.values_match, lookup_split_post;
      cbn [andb];
      try rewrite SliceOps.frozen_typed
  | _ => step_wp_basic
  end.

(**
  [open_lookup_split_if] opens the next conditional statement in
  [lookupSplitSlabBytes] and evaluates its guard expression.
*)
Local Ltac open_lookup_split_if :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HIf _ _ _) _) _ _ _ _ =>
      apply wp_hseq_step;
      apply wp_hif_step
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HIf _ _ _) _ _ _ _ =>
      apply wp_hif_step
  end;
  cbn [E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb].

(**
  [close_nil_return] discharges an early-return branch that returns a nil slice.
*)
Local Ltac close_nil_return :=
  repeat progress (first [ step_lookup_split | open_lookup_split_if ]);
  split;
  [ reflexivity
  | split; [reflexivity | intros _; reflexivity] ].

(**
  [step_decode_and_return] steps through decoding one offset pair, validating
  its range against [data], slicing [data], and returning the frozen sub-slice.

  Takes [owned_heap] ([Memory.heap]) which is the heap after owning both inputs.
  Takes [data_owned] ([Memory.mem_value]) which is the owned [data] slice value.
  Takes [Hdata_length] which proves length does not exceed capacity for [data_owned].
  Takes [Hdata_capacity] which proves [data_owned] lies within its backing block.
*)
Local Ltac step_decode_and_return owned_heap data_owned Hdata_length Hdata_capacity :=
  repeat progress step_lookup_split;
  in_seq ltac:(
    cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
         H.lookup String.eqb Ascii.eqb Bool.eqb];
    unfold GoEffectsExt.swp5;
    intro;
    cbn [SliceOps.eval];
    match goal with
    | |- context [((0 <=? ?start) && (?start <=? ?stop) && (?stop <=? ?limit))%bool] =>
        replace ((0 <=? start) && (start <=? stop) && (stop <=? limit))%bool with true
          by (symmetry; rewrite !andb_true_iff, !Z.leb_le; lia)
    end;
    cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
         StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
    norm_w;
    cbn [GoEffects.on_normal]);
  in_seq ltac:(
    cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
         H.lookup String.eqb Ascii.eqb Bool.eqb];
    unfold GoEffectsExt.swp5;
    intro;
    cbn [SliceOps.eval];
    match goal with
    | Hlength : (SliceOps.len (SliceOps.hdr_raw ?slice_value) <=
                 SliceOps.cap (SliceOps.hdr_raw ?slice_value))%nat,
      Hcapacity : (SliceOps.off (SliceOps.hdr_raw ?slice_value) +
                   SliceOps.cap (SliceOps.hdr_raw ?slice_value) <=
                   List.length (SliceOps.contents ?current_heap
                                  (SliceOps.blk (SliceOps.hdr_raw ?slice_value))))%nat |-
      context [SliceOps.hdr_raw
                 (SliceOps.value_of
                    (SliceOps.reslice (SliceOps.hdr_raw ?slice_value) _ _ _))] =>
        rewrite (hdr_raw_value_of_reslice
                   current_heap (SliceOps.hdr_raw slice_value) _ _ _
                   Hlength Hcapacity ltac:(lia));
        cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap]
    end;
    norm_w;
    match goal with
    | |- context [Nat.leb ?width ?slice_length] =>
        replace (Nat.leb width slice_length) with true
          by (symmetry; apply Nat.leb_le; cbn [SliceOps.endian_size]; lia)
    end;
    unfold SliceOps.decode_endian;
    cbn [SliceOps.endian_word_kind GoEffectsExt.w_results Nat.leb
         StringOps4.assign_results StringOps4.assign_local
         H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
    match goal with
    | |- context [SliceOps.decode_le ?width ?bytes] =>
        let offset_pair := fresh "offset_pair" in
        lazymatch width with
        | SliceOps.EW32 =>
            pose proof (decode_le32_range bytes);
            set (offset_pair := SliceOps.decode_le width bytes) in *;
            pose proof (WordBits.land_range offset_pair 65535 ltac:(lia));
            pose proof (shiftr_16_u32 offset_pair ltac:(lia))
        | SliceOps.EW64 =>
            pose proof (decode_le64_range bytes);
            set (offset_pair := SliceOps.decode_le width bytes) in *;
            pose proof (WordBits.land_range offset_pair 4294967295 ltac:(lia));
            pose proof (shiftr_32_u64 offset_pair ltac:(lia))
        end
    end;
    norm_w;
    cbn [Memory.value_valid GoEffects.on_normal];
    norm_w;
    cbn [GoEffects.on_normal]);
  repeat progress step_lookup_split;
  open_lookup_split_if;
  match goal with
  | |- context [if (?stop <? ?start) then _ else _] =>
      destruct (Z.ltb_spec stop start)
  end;
  [ close_nil_return
  | repeat progress step_lookup_split;
    open_lookup_split_if;
    match goal with
    | |- context [if (?data_length <? ?stop) then _ else _] =>
        destruct (Z.ltb_spec data_length stop)
    end;
    [ close_nil_return
    | repeat progress step_lookup_split;
      in_seq ltac:(
        cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
             H.lookup String.eqb Ascii.eqb Bool.eqb];
        unfold GoEffectsExt.swp5;
        intro;
        cbn [SliceOps.eval];
        match goal with
        | |- context [((0 <=? ?start) && (?start <=? ?stop) &&
                       (?stop <=? ?stop) && (?stop <=? ?limit))%bool] =>
            replace ((0 <=? start) && (start <=? stop) &&
                     (stop <=? stop) && (stop <=? limit))%bool with true
              by (symmetry; rewrite !andb_true_iff, !Z.leb_le; lia)
        end;
        cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
             StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
        norm_w;
        cbn [GoEffects.on_normal]);
      repeat progress step_wp_basic;
      in_seq ltac:(
        cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
             H.lookup String.eqb Ascii.eqb Bool.eqb];
        unfold GoEffectsExt.swp5;
        intro;
        cbn [SliceOps.eval];
        let Hblock := fresh "Hblock" in
        destruct (SliceOps.blk (SliceOps.hdr_raw data_owned)) as [block_id |] eqn:Hblock;
        [ rewrite (hdr_raw_value_of_reslice_some _ _ _ _ _ Hblock)
        | rewrite (hdr_raw_value_of_reslice_none _ _ _ _ Hblock) ];
        cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap
             GoEffectsExt.w_results Nat.leb StringOps4.assign_results
             StringOps4.assign_local H.lookup H.update
             String.eqb Ascii.eqb Bool.eqb Memory.value_valid];
        norm_w;
        cbn [GoEffects.on_normal]);
      repeat progress step_lookup_split;
      (split;
       [ reflexivity
       | split;
         [ try reflexivity;
           rewrite ?Nat.sub_diag;
           cbn [SliceOps.segment firstn];
           apply frozen_cap_eq_len
         | let Hinvalid_ref := fresh "Hinvalid_ref" in
           intros Hinvalid_ref;
           unfold Sem.int, GoEffects.int in Hinvalid_ref;
           match goal with
           | Href_lu : H.lookup "reference" ?entry_args = Some _,
             Hcnt_lu : H.lookup "count" ?entry_args = Some _ |- _ =>
               rewrite Href_lu, Hcnt_lu in Hinvalid_ref
           end;
           cbn in Hinvalid_ref;
           lia ] ]) ] ].

(**
  [lookup_split_all] proves contract correctness, panic-freedom, and progress
  for [lookupSplitSlabBytes] in one verification pass.
*)
Local Lemma lookup_split_all :
  EntryHeap.holds body lookup_split_pre lookup_split_post /\
  EntryHeap.never_panics body lookup_split_pre /\
  EntryHeap.never_stuck body lookup_split_pre.
Proof.
  apply (entry_all_of_vc body lookup_split_pre lookup_split_post rh_specs rh_invariants);
    [exact body_wf |].
  cbn [GoEffectsExt.program_vc_h GoEffects.program exported_program E.functions];
    split; [| exact I].
  unfold GoEffectsExt.fn_vc_h, EntryHeap.with_entry;
    cbn [GoEffects.entry body Sem.mk_func exported_entry E.parameters
         E.function_results E.body E.result_slots String.eqb Ascii.eqb Bool.eqb];
    split; [reflexivity |].
  intros args values entry_env Hargs Hprepare heap Hprecondition.
  cbn [GoEffects.arg_values] in Hargs.
  destruct (H.lookup "offsets" args) as [offsets_value |] eqn:Hoffsets_lookup;
    cbn in Hargs; [| discriminate].
  destruct (H.lookup "data" args) as [data_value |] eqn:Hdata_lookup;
    cbn in Hargs; [| discriminate].
  destruct (H.lookup "count" args) as [count_value |] eqn:Hcount_lookup;
    cbn in Hargs; [| discriminate].
  destruct (H.lookup "reference" args) as [reference_value |] eqn:Hreference_lookup;
    cbn in Hargs; [| discriminate].
  destruct (H.lookup "offsets16" args) as [offsets_u16_value |] eqn:Hoffsets_u16_lookup;
    cbn in Hargs; [| discriminate].
  injection Hargs as <-.
  open_prep_fn Hprepare Hvalues_match.
  apply andb_prop in Hvalues_match as [Hoffsets_typed Hvalues_match].
  apply andb_prop in Hvalues_match as [Hdata_typed Hvalues_match].
  apply andb_prop in Hvalues_match as [Hcount_typed Hvalues_match].
  apply andb_prop in Hvalues_match as [Hreference_typed Hvalues_match].
  apply andb_prop in Hvalues_match as [Hoffsets_u16_typed _].
  destruct (EntryHeap.typed_word_inv _ _ Hcount_typed) as [entry_count [-> Hcount_valid]].
  destruct (EntryHeap.typed_word_inv _ _ Hreference_typed)
    as [reference [-> Hreference_valid]].
  destruct (EntryHeap.typed_bool_inv _ Hoffsets_u16_typed) as [offsets16 ->].
  assert (Hcount_bounds : 0 <= entry_count < 4294967296)
    by (apply (proj1 (Words.uint32_range _)), (proj1 (Words.validb_true_iff _ _));
        exact Hcount_valid).
  assert (Hreference_bounds : 0 <= reference < 4294967296)
    by (apply (proj1 (Words.uint32_range _)), (proj1 (Words.validb_true_iff _ _));
        exact Hreference_valid).
  destruct Hprecondition
    as [_ [Hoffsets_reg [_ [Hoffsets_bytes [Hdata_reg [_ Hdata_bytes]]]]]].
  rh_entry_slice.
  open_seq;
    cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
         H.lookup String.eqb Ascii.eqb Bool.eqb];
    unfold GoEffectsExt.swp5;
    intro growth1;
    destruct (own_byte_slice growth1 heap offsets_value Hslice_reg0 Hoffsets_bytes)
      as (offsets_owned & heap1 & -> & Hoffsets_ok & _ & Hcontents_after_buffer);
    cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
         StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
    rewrite (same_shape_interface offsets_value offsets_owned
               Hoffsets_typed (proj1 Hoffsets_ok));
    cbn [orb GoEffects.on_normal];
    close_seq.
  open_seq;
    cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
         H.lookup String.eqb Ascii.eqb Bool.eqb];
    unfold GoEffectsExt.swp5;
    intro growth2;
    assert (Hdata_reg_after_offsets :
      (exists block offset slice_length slice_capacity,
         SliceOps.hdr_opt data_value = Some (block, offset, slice_length, slice_capacity) /\
         (offset + slice_capacity <= List.length (SliceOps.contents heap1 (Some block)))%nat /\
         SliceOps.ints_ok (SliceOps.contents heap1 (Some block)) /\
         (slice_length <= slice_capacity)%nat /\
         Z.of_nat slice_capacity < Core.int64_half) \/
      (SliceOps.hdr_opt data_value = None /\ data_value = Memory.InterfaceValue None))
      by (destruct Hslice_reg as [(block & offset & slice_length & slice_capacity &
                                   Hheader & Hfit & Hbytes & Hle & Hcapacity) | Hnil];
          [ left; exists block, offset, slice_length, slice_capacity;
            rewrite Hcontents_after_buffer; auto
          | right; auto ]);
    assert (Hdata_bytes_after_offsets : SliceOps.hin heap1 data_value 0 256)
      by (unfold SliceOps.hin in *;
          destruct (SliceOps.hdr_opt data_value)
            as [[[[block offset] slice_length] slice_capacity] |];
          [ rewrite Hcontents_after_buffer; exact Hdata_bytes | exact Hdata_bytes ]);
    destruct (own_byte_slice growth2 heap1 data_value
                Hdata_reg_after_offsets Hdata_bytes_after_offsets)
      as (data_owned & heap2 & -> & Hdata_ok & _ & Hcontents_after_offsets);
    assert (Hoffsets_ok_after_data : byte_slice_ok heap2 offsets_owned)
      by (unfold byte_slice_ok in *; rewrite Hcontents_after_offsets; exact Hoffsets_ok);
    cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
         StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
    rewrite (same_shape_interface data_value data_owned Hdata_typed (proj1 Hdata_ok));
    cbn [orb GoEffects.on_normal];
    close_seq.
  destruct Hoffsets_ok_after_data
    as (_ & Hoffsets_length & Hoffsets_cap_limit & Hoffsets_capacity & _),
           Hdata_ok
    as (_ & Hdata_length & Hdata_cap_limit & Hdata_capacity & _).
  unfold Core.int64_half in Hoffsets_cap_limit, Hdata_cap_limit.
  repeat progress step_lookup_split;
    open_lookup_split_if;
    destruct (Z.eqb_spec reference 0) as [-> | Hreference_nonzero];
    [close_nil_return |].
  repeat progress step_lookup_split;
    open_lookup_split_if;
    destruct (Z.ltb_spec entry_count reference) as [Hreference_gt | Hreference_le];
    [close_nil_return |].
  repeat progress step_lookup_split;
    open_lookup_split_if;
    destruct offsets16.
  - repeat progress step_lookup_split;
      open_lookup_split_if;
      match goal with
      | |- context [if (?slice_length <? ?needed) then _ else _] =>
          destruct (Z.ltb_spec slice_length needed)
      end;
      [ close_nil_return
      | step_decode_and_return heap2 data_owned Hdata_length Hdata_capacity ].
  - repeat progress step_lookup_split;
      open_lookup_split_if;
      match goal with
      | |- context [if (?slice_length <? ?needed) then _ else _] =>
          destruct (Z.ltb_spec slice_length needed)
      end;
      [ close_nil_return
      | step_decode_and_return heap2 data_owned Hdata_length Hdata_capacity ].
Qed.

(**
  [lookupSplitSlabBytes_contract] proves the exported contract and
  panic-freedom obligations for [lookupSplitSlabBytes].
*)
Theorem lookupSplitSlabBytes_contract : subject_goal.
Proof.
  unfold subject_goal; repeat split.
  - intros args initial_heap result exit_heap Hprecondition Hrun.
    exact (proj1 (proj1 lookup_split_all args initial_heap result exit_heap
                          Hprecondition Hrun)).
  - intros args initial_heap result exit_heap Hprecondition Hrun.
    exact (proj2 (proj1 lookup_split_all args initial_heap result exit_heap
                          Hprecondition Hrun)).
  - exact (proj1 (proj2 lookup_split_all)).
Qed.

(**
  [lookupSplitSlabBytes_contract_nostuck] proves that [lookupSplitSlabBytes]
  never gets stuck from any valid entry state.
*)
Theorem lookupSplitSlabBytes_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 lookup_split_all)).
Qed.
