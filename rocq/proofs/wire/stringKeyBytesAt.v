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
From RH.Subjects.proofs.wire.stringKeyBytesAt Require Import
  stringKeyBytesAt_contract_subject.
From Proofs.proofs.wire Require Import
  SearchHelpers SearchCore SearchStep SearchKeyAtStep.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [string_key_at_pre] states the entry precondition for [stringKeyBytesAt],
  bounding section flags and registering the three byte slices of [index].

  Takes [args] ([Sem.args]) which maps parameter names to entry values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
*)
Local Definition string_key_at_pre (args : Sem.args) (heap : Memory.heap) : Prop :=
  True /\
  (0 <= Sem.int args "index.Section.Flags" < 256) /\
  (0 <= Sem.int args "index.RefVector.Flags" < 256) /\
  Sem.slice_reg heap args "index.Buffer" /\
  RecordValues.slice_register heap args "index.Buffer" /\
  Sem.slice_in heap args "index.Buffer" 0 256 /\
  Sem.slice_reg heap args "index.StringOffsets" /\
  RecordValues.slice_register heap args "index.StringOffsets" /\
  Sem.slice_in heap args "index.StringOffsets" 0 256 /\
  Sem.slice_reg heap args "index.StringData" /\
  RecordValues.slice_register heap args "index.StringData" /\
  Sem.slice_in heap args "index.StringData" 0 256.

(**
  [string_key_at_post] states that [stringKeyBytesAt] returns a byte slice
  whose capacity equals its length.

  Takes [_] ([Sem.args]) which is the unused entry argument map.
  Takes [_] ([Memory.heap]) which is the unused entry heap.
  Takes [result] ([Sem.result]) which holds the returned slice value.
  Takes [_] ([Memory.heap]) which is the unused exit heap.
*)
Local Definition string_key_at_post
    (_ : Sem.args) (_ : Memory.heap) (result : Sem.result) (_ : Memory.heap) : Prop :=
  RSE.capacity (Sem.result_seq result) = RSE.length (Sem.result_seq result).

(**
  [string_key_at_specs] supplies [internal_lookup_spec] for the internal call
  to [lookupSplitSlabBytes].
*)
Local Definition string_key_at_specs : string -> GoEffects.spec :=
  fun callee =>
    if String.eqb callee "lookupSplitSlabBytes"
    then internal_lookup_spec
    else GoEffects.no_spec.

(**
  [step_freeze] advances one [#slice.freeze] call and simplifies the resulting
  header and interface validity obligation.
*)
Local Ltac step_freeze :=
  in_seq ltac:(
    cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
         H.lookup String.eqb Ascii.eqb Bool.eqb];
    unfold GoEffectsExt.swp5;
    intro;
    cbn [SliceOps.eval SliceOps.hdr_raw SliceOps.blk SliceOps.off
         SliceOps.len SliceOps.cap SliceOps.nil_hdr
         GoEffectsExt.w_results Nat.leb StringOps4.assign_results
         StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
    try rewrite hdr_raw_val;
    cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap SliceOps.nil_hdr
         GoEffectsExt.w_results Nat.leb StringOps4.assign_results
         StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
    try rewrite (Memory.typed_value_valid Memory.Interface _ (SliceOps.frozen_typed _));
    norm_w;
    cbn [Memory.value_valid GoEffects.on_normal]).

(**
  [close_nil_string_key] discharges an early-return branch of
  [stringKeyBytesAt] that returns a nil slice.
*)
Local Ltac close_nil_string_key :=
  repeat progress (
    cbv beta;
    repeat lazymatch goal with
    | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
        apply GoEffectsExt.wp_hseq_assoc_ext
    end;
    first
    [ step_wp_basic
    | lazymatch goal with
      | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HCall [_] "#slice.freeze" _) _) _ _ _ _ =>
          step_freeze
      end
    | open_wp_if ]);
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HReturn _) _) _ _ _ _ =>
      apply wp_hseq_step;
      apply wp_hreturn_step
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HReturn _) _ _ _ _ =>
      apply wp_hreturn_step
  end;
  cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb
       GoEffects.ret_post GoEffects.arity GoEffects.spec_post];
  unfold H.values_match, string_key_at_post;
  cbn [andb];
  split; reflexivity.

(**
  [step_buffer_le32] steps through reslicing [index.Buffer] and decoding one
  32-bit little-endian integer.

  Takes [Hbuffer_length] which bounds the length of the owned buffer slice.
*)
Local Ltac step_buffer_le32 Hbuffer_length :=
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
        cbn [SliceOps.endian_size SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap]
    end;
    norm_w;
    match goal with
    | |- context [Nat.leb 4 ?slice_length] =>
        replace (Nat.leb 4 slice_length) with true
          by (symmetry; apply Nat.leb_le; lia)
    end;
    unfold SliceOps.decode_endian, Words.of_Z;
    cbn [SliceOps.endian_word_kind GoEffectsExt.w_results Nat.leb
         StringOps4.assign_results StringOps4.assign_local
         H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
    match goal with
    | |- context [SliceOps.decode_le SliceOps.EW32 ?bytes] =>
        let decoded := fresh "decoded" in
        let Hdecoded := fresh "Hdecoded" in
        set (decoded := SliceOps.decode_le SliceOps.EW32 bytes) in *;
        pose proof (decode_le32_range bytes) as Hdecoded;
        fold decoded in Hdecoded
    end;
    norm_w;
    cbn [Memory.value_valid GoEffects.on_normal];
    norm_w;
    cbn [GoEffects.on_normal]).

(**
  [finish_key_tail] discharges the shared tail of [stringKeyBytesAt] after the
  target record row [record_row] has been computed, decoding the string reference
  and calling [lookupSplitSlabBytes].

  Takes [record_row] ([Z]) which is the selected record row index.
  Takes [Hoffsets_owned] which establishes [owned_or_nil] for [StringOffsets].
  Takes [Hdata_owned] which establishes [owned_or_nil] for [StringData].
  Takes [Hrecord_contents] which shows record allocation preserves slice contents.
  Takes [Hbuffer_length] which bounds the length of the owned buffer slice.
*)
Local Ltac finish_key_tail
    record_row Hoffsets_owned Hdata_owned Hrecord_contents Hbuffer_length :=
  match goal with
  | Hstride : H.lookup "index.Section.Stride" _ =
              Some (Memory.WordValue (Words.Word Words.Uint32 ?section_stride)) |- _ =>
      assert (Hrow_product_bounds :
        0 <= record_row * section_stride <= 4294967295 * 4294967295) by nia
  end;
  repeat progress step_wp_basic;
  open_wp_if;
  match goal with
  | |- context [if (?slice_length <? ?needed) then _ else _] =>
      destruct (Z.ltb_spec slice_length needed)
  end;
  [ close_nil_string_key |];
  repeat progress step_wp_basic;
  step_buffer_le32 Hbuffer_length;
  repeat progress step_wp_basic;
  open_seq;
  cbn [GoEffectsExt.wp SliceOps.slice_call StringOps3.string_call
       StringOps2.string_call StringOps.string_call E.eval_values E.eval_expr
       H.lookup String.eqb Ascii.eqb Bool.eqb];
  prep_call;
  match goal with
  | |- context [H.values_match ?call_values ?param_types] =>
      replace (H.values_match call_values param_types) with true
        by (unfold H.values_match;
            cbn [Memory.typed Memory.scalar_valid Words.typed Words.kind_eqb
                 Words.value_kind Words.value_integer andb];
            norm_w;
            rw_iface_typed_unfolded;
            reflexivity)
  end;
  cbn [GoEffects.ret_hyp GoEffects.arity EntryHeap.with_entry string_key_at_specs
       String.eqb Ascii.eqb Bool.eqb internal_lookup_spec
       GoEffects.spec_pre GoEffects.spec_post];
  split;
  [ eexists _, _, _, _, _;
    ssplit; try reflexivity; try lia;
    [ apply (owned_or_nil_contents _ _ _ (Hrecord_contents _ _) Hoffsets_owned)
    | apply (owned_or_nil_contents _ _ _ (Hrecord_contents _ _) Hdata_owned) ]
  |];
  intros return_values post_heap Hlookup_post Hreturn_match;
  destruct (Hlookup_post _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl)
    as (returned_slice & -> & Hreturned_owned & Hreturned_cap_eq & _ & _ & _);
  cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
       StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
  try rewrite (Memory.typed_value_valid _ _ (proj1 (proj1 Hreturned_owned)));
  cbn [GoEffects.on_normal];
  close_seq;
  destruct (proj2 Hreturned_owned)
    as [-> | (return_block & return_offset & return_length & return_capacity & ->)];
  [ step_freeze;
    apply wp_hreturn_step;
    cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb
         GoEffects.ret_post GoEffects.arity GoEffects.spec_post];
    unfold H.values_match, string_key_at_post;
    cbn [andb];
    split; reflexivity
  | rewrite hdr_raw_val in Hreturned_cap_eq;
    cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap] in Hreturned_cap_eq;
    step_freeze;
    apply wp_hreturn_step;
    cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb
         GoEffects.ret_post GoEffects.arity GoEffects.spec_post];
    unfold H.values_match, string_key_at_post;
    cbn [andb];
    rewrite SliceOps.frozen_typed;
    split;
    [ reflexivity
    | rewrite Hreturned_cap_eq, Nat.sub_diag;
      cbn [SliceOps.segment firstn];
      apply frozen_cap_eq_len ] ].

(**
  [string_key_at_all] proves contract correctness, panic-freedom, and progress
  for [stringKeyBytesAt] in one verification pass.
*)
Local Lemma string_key_at_all :
  EntryHeap.holds body string_key_at_pre string_key_at_post /\
  EntryHeap.never_panics body string_key_at_pre /\
  EntryHeap.never_stuck body string_key_at_pre.
Proof.
  apply (entry_all_of_vc body string_key_at_pre string_key_at_post
           string_key_at_specs rh_invariants);
    [exact body_wf |].
  cbn [GoEffectsExt.program_vc_h GoEffects.program body Sem.mk_func
       exported_program E.functions];
    split;
    [| split;
       [ unfold body, exported_entry, string_key_at_specs;
         solve_internal_lookup_vc
       | exact I ] ].
  unfold GoEffectsExt.fn_vc_h, EntryHeap.with_entry;
    cbn [GoEffects.entry body Sem.mk_func exported_entry E.parameters
         E.function_results E.body E.result_slots String.eqb Ascii.eqb Bool.eqb];
    split; [reflexivity |].
  intros args values entry_env Hargs Hprepare heap Hprecondition.
  cbn [GoEffects.arg_values] in Hargs.
  repeat match type of Hargs with
  | context [match H.lookup ?param_name args with _ => _ end] =>
      let param_value := fresh "param_value" in
      let Hlookup := fresh "Hlookup" in
      destruct (H.lookup param_name args) as [param_value |] eqn:Hlookup;
      cbn in Hargs;
      [| discriminate]
  end.
  injection Hargs as <-.
  open_prep_fn Hprepare Hvalues_match.
  repeat match type of Hvalues_match with
  | (_ && _)%bool = true =>
      apply andb_prop in Hvalues_match as [? Hvalues_match]
  end.
  repeat match goal with
  | Htyped : Memory.typed (Memory.Word Words.Uint32) ?word_value = true |- _ =>
      let word_integer := fresh "word_integer" in
      let Hvalid := fresh "Hvalid" in
      destruct (EntryHeap.typed_word_inv Words.Uint32 word_value Htyped)
        as [word_integer [-> Hvalid]];
      assert (0 <= word_integer < 4294967296)
        by (apply (proj1 (Words.uint32_range _)), (proj1 (Words.validb_true_iff _ _));
            exact Hvalid);
      clear Htyped Hvalid
  | Htyped : Memory.typed (Memory.Scalar Core.TBool) ?bool_value = true |- _ =>
      let flag := fresh "flag" in
      destruct (EntryHeap.typed_bool_inv bool_value Htyped) as [flag ->];
      clear Htyped
  | Htyped : Memory.typed (Memory.Scalar Core.TInt) ?int_value = true |- _ =>
      let integer_value := fresh "integer_value" in
      let Hvalid := fresh "Hvalid" in
      destruct (EntryHeap.typed_int_inv int_value Htyped) as [integer_value [-> Hvalid]];
      pose proof (scalar_int_bounds integer_value Htyped);
      clear Htyped
  end.
  destruct Hprecondition
    as (_ & _ & _ & Hbuffer_reg & _ & Hbuffer_bytes &
        Hoffsets_reg & _ & Hoffsets_bytes &
        Hdata_reg & _ & Hdata_bytes).
  rh_entry_slice.
  match goal with
  | Hbuffer_lookup  : H.lookup "index.Buffer" args = Some ?buffer_input,
    Hoffsets_lookup : H.lookup "index.StringOffsets" args = Some ?offsets_input,
    Hdata_lookup    : H.lookup "index.StringData" args = Some ?data_input |- _ =>
    open_seq;
      cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
           H.lookup String.eqb Ascii.eqb Bool.eqb];
      unfold GoEffectsExt.swp5;
      intro growth1;
      destruct (own_entry_to_owned growth1 heap buffer_input Hslice_reg1 Hbuffer_bytes)
        as (buffer_owned & heap1 & -> & Hbuffer_owned_after_buffer & _ &
            Hcontents_after_buffer & _);
      cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
           StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
      match goal with
      | Htyped : Memory.typed Memory.Interface buffer_input = true |- _ =>
          rewrite (same_shape_interface buffer_input buffer_owned Htyped
                     (proj1 (proj1 Hbuffer_owned_after_buffer)))
      end;
      cbn [orb GoEffects.on_normal];
      close_seq;
    open_seq;
      cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
           H.lookup String.eqb Ascii.eqb Bool.eqb];
      unfold GoEffectsExt.swp5;
      intro growth2;
      assert (Hoffsets_reg_after_buffer :
        (exists block offset slice_length slice_capacity,
           SliceOps.hdr_opt offsets_input =
             Some (block, offset, slice_length, slice_capacity) /\
           (offset + slice_capacity <=
            List.length (SliceOps.contents heap1 (Some block)))%nat /\
           SliceOps.ints_ok (SliceOps.contents heap1 (Some block)) /\
           (slice_length <= slice_capacity)%nat /\
           Z.of_nat slice_capacity < Core.int64_half) \/
        (SliceOps.hdr_opt offsets_input = None /\
         offsets_input = Memory.InterfaceValue None))
        by (destruct Hslice_reg0 as [(block & offset & slice_length & slice_capacity &
                                      Hheader & Hfit & Hbytes & Hle & Hcapacity) | Hnil];
            [ left; exists block, offset, slice_length, slice_capacity;
              rewrite Hcontents_after_buffer; auto
            | right; auto ]);
      assert (Hoffsets_bytes_after_buffer : SliceOps.hin heap1 offsets_input 0 256)
        by (unfold SliceOps.hin in *;
            destruct (SliceOps.hdr_opt offsets_input)
              as [[[[block offset] slice_length] slice_capacity] |];
            [ rewrite Hcontents_after_buffer; exact Hoffsets_bytes | exact Hoffsets_bytes ]);
      destruct (own_entry_to_owned growth2 heap1 offsets_input
                  Hoffsets_reg_after_buffer Hoffsets_bytes_after_buffer)
        as (offsets_owned & heap2 & -> & Hoffsets_owned_after_offsets & _ &
            Hcontents_after_offsets & _);
      cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
           StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
      match goal with
      | Htyped : Memory.typed Memory.Interface offsets_input = true |- _ =>
          rewrite (same_shape_interface offsets_input offsets_owned Htyped
                     (proj1 (proj1 Hoffsets_owned_after_offsets)))
      end;
      cbn [orb GoEffects.on_normal];
      close_seq;
    open_seq;
      cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
           H.lookup String.eqb Ascii.eqb Bool.eqb];
      unfold GoEffectsExt.swp5;
      intro growth3;
      assert (Hdata_reg_after_offsets :
        (exists block offset slice_length slice_capacity,
           SliceOps.hdr_opt data_input =
             Some (block, offset, slice_length, slice_capacity) /\
           (offset + slice_capacity <=
            List.length (SliceOps.contents heap2 (Some block)))%nat /\
           SliceOps.ints_ok (SliceOps.contents heap2 (Some block)) /\
           (slice_length <= slice_capacity)%nat /\
           Z.of_nat slice_capacity < Core.int64_half) \/
        (SliceOps.hdr_opt data_input = None /\
         data_input = Memory.InterfaceValue None))
        by (destruct Hslice_reg as [(block & offset & slice_length & slice_capacity &
                                     Hheader & Hfit & Hbytes & Hle & Hcapacity) | Hnil];
            [ left; exists block, offset, slice_length, slice_capacity;
              rewrite Hcontents_after_offsets, Hcontents_after_buffer; auto
            | right; auto ]);
      assert (Hdata_bytes_after_offsets : SliceOps.hin heap2 data_input 0 256)
        by (unfold SliceOps.hin in *;
            destruct (SliceOps.hdr_opt data_input)
              as [[[[block offset] slice_length] slice_capacity] |];
            [ rewrite Hcontents_after_offsets, Hcontents_after_buffer;
              exact Hdata_bytes
            | exact Hdata_bytes ]);
      destruct (own_entry_to_owned growth3 heap2 data_input
                  Hdata_reg_after_offsets Hdata_bytes_after_offsets)
        as (data_owned & heap3 & -> & Hdata_owned_after_data & _ & Hcontents_after_data & _);
      cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
           StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
      match goal with
      | Htyped : Memory.typed Memory.Interface data_input = true |- _ =>
          rewrite (same_shape_interface data_input data_owned Htyped
                     (proj1 (proj1 Hdata_owned_after_data)))
      end;
      cbn [orb GoEffects.on_normal];
      close_seq
  end.
  assert (Hbuffer_owned_after_data : owned_or_nil heap3 buffer_owned)
    by (apply (owned_or_nil_contents heap1 heap3 buffer_owned
                 ltac:(intro;
                       rewrite Hcontents_after_data, Hcontents_after_offsets;
                       reflexivity)
                 Hbuffer_owned_after_buffer)).
  assert (Hoffsets_owned_after_data : owned_or_nil heap3 offsets_owned)
    by (apply (owned_or_nil_contents heap2 heap3 offsets_owned
                 Hcontents_after_data Hoffsets_owned_after_offsets)).
  pose proof (proj1 (proj1 Hbuffer_owned_after_data)).
  pose proof (proj1 (proj1 Hoffsets_owned_after_data)).
  pose proof (proj1 (proj1 Hdata_owned_after_data)).
  destruct (proj1 Hbuffer_owned_after_data)
    as (_ & Hbuffer_length & Hbuffer_cap_limit & Hbuffer_capacity & _).
  unfold Core.int64_half in Hbuffer_cap_limit.
  repeat progress step_wp_basic.
  assert (Hrecord_contents :
    forall record_type fields block,
      SliceOps.contents (heap3 ++ [Memory.Object record_type (Memory.RecordValue fields)])%list
        block =
      SliceOps.contents heap3 block)
    by (intros; apply contents_snoc_record).
  open_wp_if;
    match goal with
    | |- context [if (?position <? 0) then _ else _] =>
        destruct (Z.ltb_spec position 0)
    end;
    [ close_nil_string_key | repeat progress step_wp_basic; open_wp_if ];
    match goal with
    | |- context [if (?key_count <=? ?position) then _ else _] =>
        destruct (Z.leb_spec key_count position)
    end;
    [ close_nil_string_key | repeat progress step_wp_basic; open_wp_if ];
    match goal with
    | |- context [if (?section_stride <? ?min_stride) then _ else _] =>
        destruct (Z.ltb_spec section_stride min_stride)
    end;
    [ close_nil_string_key | repeat progress step_wp_basic; open_wp_if ].
  match goal with
  | |- context [if ?ref_present then _ else _] => destruct ref_present
  end.
  - repeat progress step_wp_basic; open_wp_if;
      match goal with
      | |- context [if (?slice_length <? ?needed) then _ else _] =>
          destruct (Z.ltb_spec slice_length needed)
      end;
      [close_nil_string_key |].
    repeat progress step_wp_basic;
      step_buffer_le32 Hbuffer_cap_limit;
      repeat progress step_wp_basic;
      open_wp_if;
      match goal with
      | |- context [if (?ref_value =? 0) then _ else _] =>
          destruct (Z.eqb_spec ref_value 0);
          [ close_nil_string_key
          | finish_key_tail
              (ref_value - 1) Hoffsets_owned_after_data Hdata_owned_after_data
              Hrecord_contents Hbuffer_cap_limit ]
      end.
  - repeat progress step_wp_basic; open_wp_if;
      match goal with
      | |- context [if (4294967295 <? ?row_value) then _ else _] =>
          destruct (Z.ltb_spec 4294967295 row_value);
          [ close_nil_string_key
          | finish_key_tail
              row_value Hoffsets_owned_after_data Hdata_owned_after_data
              Hrecord_contents Hbuffer_cap_limit ]
      end.
Qed.

(**
  [stringKeyBytesAt_contract] proves the exported contract and panic-freedom
  obligations for [stringKeyBytesAt].
*)
Theorem stringKeyBytesAt_contract : subject_goal.
Proof.
  unfold subject_goal; split.
  - intros args initial_heap result exit_heap Hprecondition Hrun.
    exact (proj1 string_key_at_all args initial_heap result exit_heap Hprecondition Hrun).
  - exact (proj1 (proj2 string_key_at_all)).
Qed.

(**
  [stringKeyBytesAt_contract_nostuck] proves that [stringKeyBytesAt] never gets
  stuck from any valid entry state.
*)
Theorem stringKeyBytesAt_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 string_key_at_all)).
Qed.
