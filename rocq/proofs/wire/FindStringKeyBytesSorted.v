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
From RH.Subjects.proofs.wire.FindStringKeyBytesSorted Require Import
  FindStringKeyBytes_sorted_subject.
From Proofs.proofs.wire Require Import
  SearchHelpers SearchCore SearchStep SearchKeyAtStep SearchBSearch.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [find_sorted_post] states the sorted exact-lookup postcondition for
  [FindStringKeyBytes]: when found, the returned index points to [key]; when
  not found, index [0] is returned and no entry equals [key].

  Takes [args] ([Sem.args]) which maps entry parameter names to values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [result] ([Sem.result]) which holds the returned index and found flag.
  Takes [_] ([Memory.heap]) which is the unused exit heap.
*)
Local Definition find_sorted_post
    (args : Sem.args) (heap : Memory.heap) (result : Sem.result) (_ : Memory.heap)
    : Prop :=
  keys_sorted (arg_key_at heap args) (Sem.int args "index.Count") ->
  (Sem.result_bool_at 1 result = true ->
    0 <= Sem.result_int_at 0 result < Sem.int args "index.Count" /\
    arg_key_at heap args (Sem.result_int_at 0 result) = arg_hview heap args "key") /\
  (Sem.result_bool_at 1 result = false ->
    Sem.result_int_at 0 result = 0 /\
    forall key_index,
      0 <= key_index < Sem.int args "index.Count" ->
      arg_key_at heap args key_index <> arg_hview heap args "key").

(**
  [find_sorted_specs] supplies internal specifications for [stringKeyBytesAt]
  and [lookupSplitSlabBytes].
*)
Local Definition find_sorted_specs : string -> GoEffects.spec :=
  fun callee =>
    if String.eqb callee "stringKeyBytesAt"
    then internal_key_at_spec
    else if String.eqb callee "lookupSplitSlabBytes"
         then internal_lookup_spec
         else GoEffects.no_spec.

(**
  [find_sorted_types] lists the local registers assigned inside the
  binary-search loop of [FindStringKeyBytes] together with their memory types.
*)
Local Definition find_sorted_types : list (string * Memory.mem_type) :=
  [ ("#t4", Memory.Scalar Core.TInt);
    ("middle", Memory.Scalar Core.TInt);
    ("#t6", Memory.Pointer "StringKeyIndex");
    ("#t7", ski_type);
    ("#t8", Memory.Interface);
    ("#t9", Memory.Interface);
    ("#t10", Memory.Interface);
    ("#t11", Memory.Word Words.Uint32);
    ("#t12", Memory.Word Words.Uint32);
    ("#t13", Memory.Word Words.Uint32);
    ("#t14", Memory.Word Words.Uint32);
    ("#t15", Memory.Scalar Core.TBool);
    ("#t16", Memory.Scalar Core.TInt);
    ("#t17", Memory.Word Words.Uint32);
    ("#t18", Memory.Word Words.Uint32);
    ("#t19", Memory.Word Words.Uint32);
    ("#t20", Memory.Word Words.Uint32);
    ("#t21", Memory.Scalar Core.TBool);
    ("#t22", Memory.Scalar Core.TInt);
    ("#t23", Memory.Word Words.Uint32);
    ("#t24", Memory.Word Words.Uint32);
    ("#t25", Memory.Word Words.Uint32);
    ("#t26", Memory.Word Words.Uint32);
    ("#t27", Memory.Scalar Core.TBool);
    ("#t5", Memory.Interface);
    ("#t28", Memory.Scalar Core.TInt);
    ("order", Memory.Scalar Core.TInt);
    ("low", Memory.Scalar Core.TInt);
    ("high", Memory.Scalar Core.TInt) ].

(**
  [find_sorted_types_nodup] proves that all register names in
  [find_sorted_types] are distinct.
*)
Local Lemma find_sorted_types_nodup : NoDup (map fst find_sorted_types).
Proof.
  repeat constructor; cbn; intuition discriminate.
Qed.

(**
  [find_sorted_invariant] states the binary-search loop invariant for sorted
  [FindStringKeyBytes], preserving slice contents, index fields, and strict
  ordering outside [[low, high)].

  Takes [entry_env] ([E.env]) which is the entry parameter environment.
  Takes [entry_heap] ([Memory.heap]) which is the entry heap.
  Takes [local_env] ([E.env]) which is the current local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Definition find_sorted_invariant
    (entry_env : E.env) (entry_heap : Memory.heap)
    (local_env : E.env) (heap : Memory.heap) : Prop :=
  exists index_slot buffer_slice offsets_slice data_slice key_slice
         section_offset section_byte_length section_count section_stride
         section_present section_flags
         ref_vector_offset ref_vector_byte_length ref_vector_count ref_vector_stride
         ref_vector_present ref_vector_flags
         start_index key_count key_offset string_count offsets16 low high,
    H.lookup "index" local_env =
      Some (Memory.PointerValue "StringKeyIndex" (Memory.Addr (S index_slot) [])) /\
    nth_error heap index_slot =
      Some (Memory.Object ski_type
        (ski_rec buffer_slice offsets_slice data_slice
          section_offset section_byte_length section_count section_stride
          section_present section_flags
          ref_vector_offset ref_vector_byte_length ref_vector_count ref_vector_stride
          ref_vector_present ref_vector_flags
          start_index key_count key_offset string_count offsets16)) /\
    H.lookup "key" local_env = Some key_slice /\
    H.lookup "low" local_env = Some (Memory.Leaf (Core.VInt low)) /\
    H.lookup "high" local_env = Some (Memory.Leaf (Core.VInt high)) /\
    owned_or_nil heap buffer_slice /\
    owned_or_nil heap offsets_slice /\
    owned_or_nil heap data_slice /\
    owned_or_nil heap key_slice /\
    0 <= section_offset < 4294967296 /\
    0 <= section_byte_length < 4294967296 /\
    0 <= section_count < 4294967296 /\
    0 <= section_stride < 4294967296 /\
    0 <= ref_vector_offset < 4294967296 /\
    0 <= ref_vector_byte_length < 4294967296 /\
    0 <= ref_vector_count < 4294967296 /\
    0 <= ref_vector_stride < 4294967296 /\
    0 <= start_index < 4294967296 /\
    0 <= key_count < 4294967296 /\
    0 <= key_offset < 4294967296 /\
    0 <= string_count < 4294967296 /\
    Memory.scalar_valid Core.TInt (Core.VInt section_flags) = true /\
    Memory.scalar_valid Core.TInt (Core.VInt ref_vector_flags) = true /\
    SliceOps.elements heap (SliceOps.hdr_raw buffer_slice) =
      arg_hview entry_heap entry_env "index.Buffer" /\
    SliceOps.elements heap (SliceOps.hdr_raw offsets_slice) =
      arg_hview entry_heap entry_env "index.StringOffsets" /\
    SliceOps.elements heap (SliceOps.hdr_raw data_slice) =
      arg_hview entry_heap entry_env "index.StringData" /\
    SliceOps.elements heap (SliceOps.hdr_raw key_slice) =
      arg_hview entry_heap entry_env "key" /\
    GoEffects.int entry_env "index.Section.Offset" = section_offset /\
    GoEffects.int entry_env "index.Section.Stride" = section_stride /\
    GoEffects.int entry_env "index.RefVector.Offset" = ref_vector_offset /\
    GoEffects.int entry_env "index.Start" = start_index /\
    GoEffects.int entry_env "index.Count" = key_count /\
    GoEffects.int entry_env "index.KeyOffset" = key_offset /\
    GoEffects.int entry_env "index.StringCount" = string_count /\
    GoEffects.bool entry_env "index.RefVector.Present" = ref_vector_present /\
    GoEffects.bool entry_env "index.Offsets16" = offsets16 /\
    0 <= low <= high /\
    high <= key_count /\
    reg_typed_map find_sorted_types local_env /\
    (keys_sorted (arg_key_at entry_heap entry_env) key_count ->
      (forall key_index,
         0 <= key_index < low ->
         SliceOps.lex_compare
           (arg_key_at entry_heap entry_env key_index)
           (arg_hview entry_heap entry_env "key") < 0) /\
      (forall key_index,
         high <= key_index < key_count ->
         0 < SliceOps.lex_compare
               (arg_key_at entry_heap entry_env key_index)
               (arg_hview entry_heap entry_env "key"))).

(**
  [find_sorted_invariants] registers [find_sorted_invariant] for the single
  binary-search loop of [FindStringKeyBytes].
*)
Local Definition find_sorted_invariants
    : string -> E.env -> Memory.heap -> GoEffects.invariants :=
  fun fn entry_env entry_heap =>
    if String.eqb fn "FindStringKeyBytes"
    then [(Sem.loop_of body "FindStringKeyBytes" 0,
           find_sorted_invariant entry_env entry_heap)]
    else [].

(**
  [step_find_sorted_reg] advances one loop register assignment or struct field
  load in [FindStringKeyBytes] while preserving [find_sorted_types].

  Takes [Hregister_types] ([ident]) which names the [reg_typed_map] hypothesis.
*)
Local Ltac step_find_sorted_reg Hregister_types :=
  step_bsearch_reg find_sorted_types find_sorted_types_nodup Hregister_types.

(**
  [find_sorted_all] proves sorted exact-lookup correctness, panic-freedom, and
  progress for [FindStringKeyBytes] in one verification pass.
*)
Local Lemma find_sorted_all :
  EntryHeap.holds body (fun args heap => subject_pre (args, heap))
    find_sorted_post /\
  EntryHeap.never_panics body (fun args heap => subject_pre (args, heap)) /\
  EntryHeap.never_stuck body (fun args heap => subject_pre (args, heap)).
Proof.
  apply (entry_all_of_vc body (fun args heap => subject_pre (args, heap))
           find_sorted_post find_sorted_specs find_sorted_invariants);
    [ exact body_wf | ].
  cbn [GoEffectsExt.program_vc_h GoEffects.program body Sem.mk_func
       exported_program E.functions].
  split;
    [
    | split;
        [ unfold body, exported_entry, find_sorted_specs;
          solve_internal_key_at_vc
        | split;
            [ unfold body, exported_entry, find_sorted_specs;
              solve_internal_lookup_vc
            | exact I ] ] ].
  unfold GoEffectsExt.fn_vc_h, EntryHeap.with_entry, find_sorted_invariants.
  cbn [GoEffects.entry body Sem.mk_func exported_entry E.parameters
       E.function_results E.body E.result_slots String.eqb Ascii.eqb Bool.eqb].
  split; [ reflexivity | ].
  intros args values entry_env Hargs Hprepare heap Hpre.
  cbn [GoEffects.arg_values] in Hargs.
  repeat match type of Hargs with
  | context [match H.lookup ?key args with _ => _ end] =>
      let param_value := fresh "param_value" in
      let Hlookup := fresh "Hlookup" in
      destruct (H.lookup key args) as [param_value|] eqn:Hlookup;
      cbn in Hargs;
      [ | discriminate ]
  end.
  injection Hargs as <-.
  open_prep_fn Hprepare Hvalues_match.
  repeat match type of Hvalues_match with
  | (_ && _)%bool = true =>
      apply andb_prop in Hvalues_match as [? Hvalues_match]
  end.
  repeat match goal with
  | Htyped : Memory.typed (Memory.Word Words.Uint32) ?value = true |- _ =>
      let word_value := fresh "word_value" in
      let Hvalid := fresh "Hvalid" in
      destruct (EntryHeap.typed_word_inv Words.Uint32 value Htyped)
        as [word_value [-> Hvalid]];
      assert (0 <= word_value < 4294967296) by
        (apply (proj1 (Words.uint32_range _)), (proj1 (Words.validb_true_iff _ _));
         exact Hvalid);
      clear Htyped Hvalid
  | Htyped : Memory.typed (Memory.Scalar Core.TBool) ?value = true |- _ =>
      let bool_value := fresh "bool_value" in
      destruct (EntryHeap.typed_bool_inv value Htyped) as [bool_value ->];
      clear Htyped
  | Htyped : Memory.typed (Memory.Scalar Core.TInt) ?value = true |- _ =>
      let int_value := fresh "int_value" in
      destruct (EntryHeap.typed_int_inv value Htyped) as [int_value [-> _]];
      pose proof (scalar_int_bounds int_value Htyped);
      clear Htyped
  end.
  unfold subject_pre in Hpre.
  cbn [fst snd] in Hpre.
  destruct Hpre as
    (_ & _ & _ & Hbuffer_reg & _ & Hbuffer_in &
     Hoffsets_reg & _ & Hoffsets_in &
     Hdata_reg & _ & Hdata_in &
     Hkey_reg & _ & Hkey_in).
  rh_entry_slice.
  match goal with
  | Hbuffer_lookup  : H.lookup "index.Buffer" args = Some ?buffer_input,
    Hoffsets_lookup : H.lookup "index.StringOffsets" args = Some ?offsets_input,
    Hdata_lookup    : H.lookup "index.StringData" args = Some ?data_input,
    Hkey_lookup     : H.lookup "key" args = Some ?key_input |- _ =>
      open_seq;
      cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
           H.lookup String.eqb Ascii.eqb Bool.eqb];
      unfold GoEffectsExt.swp5;
      intro fresh_block_buffer;
      destruct (own_entry_to_owned fresh_block_buffer heap buffer_input Hslice_reg2 Hbuffer_in)
        as (buffer_owned & heap1 & -> & Hbuffer_owned_after_buffer &
            Hbuffer_elems_after_buffer & Hcontents_after_buffer & _);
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
      intro fresh_block_offsets;
      assert (Hoffsets_valid_after_buffer :
        (exists block offset length capacity,
           SliceOps.hdr_opt offsets_input = Some (block, offset, length, capacity) /\
           (offset + capacity <= List.length (SliceOps.contents heap1 (Some block)))%nat /\
           SliceOps.ints_ok (SliceOps.contents heap1 (Some block)) /\
           (length <= capacity)%nat /\
           Z.of_nat capacity < Core.int64_half) \/
        (SliceOps.hdr_opt offsets_input = None /\
         offsets_input = Memory.InterfaceValue None)) by
        (destruct Hslice_reg1
           as [(block & offset & length & capacity & ? & ? & ? & ? & ?) | ?];
         [ left; exists block, offset, length, capacity; rewrite Hcontents_after_buffer; auto
         | right; auto ]);
      assert (Hoffsets_in_after_buffer : SliceOps.hin heap1 offsets_input 0 256) by
        (unfold SliceOps.hin in *;
         destruct (SliceOps.hdr_opt offsets_input) as [[[[block offset] length] capacity]|];
         [ rewrite Hcontents_after_buffer; exact Hoffsets_in
         | exact Hoffsets_in ]);
      destruct (own_entry_to_owned fresh_block_offsets heap1 offsets_input
                  Hoffsets_valid_after_buffer Hoffsets_in_after_buffer)
        as (offsets_owned & heap2 & -> & Hoffsets_owned_after_offsets &
            Hoffsets_elems_after_offsets & Hcontents_after_offsets & _);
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
      intro fresh_block_data;
      assert (Hdata_valid_after_offsets :
        (exists block offset length capacity,
           SliceOps.hdr_opt data_input = Some (block, offset, length, capacity) /\
           (offset + capacity <= List.length (SliceOps.contents heap2 (Some block)))%nat /\
           SliceOps.ints_ok (SliceOps.contents heap2 (Some block)) /\
           (length <= capacity)%nat /\
           Z.of_nat capacity < Core.int64_half) \/
        (SliceOps.hdr_opt data_input = None /\ data_input = Memory.InterfaceValue None)) by
        (destruct Hslice_reg0
           as [(block & offset & length & capacity & ? & ? & ? & ? & ?) | ?];
         [ left; exists block, offset, length, capacity;
           rewrite Hcontents_after_offsets, Hcontents_after_buffer; auto
         | right; auto ]);
      assert (Hdata_in_after_offsets : SliceOps.hin heap2 data_input 0 256) by
        (unfold SliceOps.hin in *;
         destruct (SliceOps.hdr_opt data_input) as [[[[block offset] length] capacity]|];
         [ rewrite Hcontents_after_offsets, Hcontents_after_buffer; exact Hdata_in
         | exact Hdata_in ]);
      destruct (own_entry_to_owned fresh_block_data heap2 data_input
                  Hdata_valid_after_offsets Hdata_in_after_offsets)
        as (data_owned & heap3 & -> & Hdata_owned_after_data &
            Hdata_elems_after_data & Hcontents_after_data & _);
      cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
           StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
      match goal with
      | Htyped : Memory.typed Memory.Interface data_input = true |- _ =>
          rewrite (same_shape_interface data_input data_owned Htyped
                     (proj1 (proj1 Hdata_owned_after_data)))
      end;
      cbn [orb GoEffects.on_normal];
      close_seq;
      open_seq;
      cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
           H.lookup String.eqb Ascii.eqb Bool.eqb];
      unfold GoEffectsExt.swp5;
      intro fresh_block_key;
      assert (Hkey_valid_after_data :
        (exists block offset length capacity,
           SliceOps.hdr_opt key_input = Some (block, offset, length, capacity) /\
           (offset + capacity <= List.length (SliceOps.contents heap3 (Some block)))%nat /\
           SliceOps.ints_ok (SliceOps.contents heap3 (Some block)) /\
           (length <= capacity)%nat /\
           Z.of_nat capacity < Core.int64_half) \/
        (SliceOps.hdr_opt key_input = None /\ key_input = Memory.InterfaceValue None)) by
        (destruct Hslice_reg as [(block & offset & length & capacity & ? & ? & ? & ? & ?) | ?];
         [ left; exists block, offset, length, capacity;
           rewrite Hcontents_after_data, Hcontents_after_offsets, Hcontents_after_buffer; auto
         | right; auto ]);
      assert (Hkey_in_after_data : SliceOps.hin heap3 key_input 0 256) by
        (unfold SliceOps.hin in *;
         destruct (SliceOps.hdr_opt key_input) as [[[[block offset] length] capacity]|];
         [ rewrite Hcontents_after_data, Hcontents_after_offsets,
             Hcontents_after_buffer;
           exact Hkey_in
         | exact Hkey_in ]);
      destruct (own_entry_to_owned fresh_block_key heap3 key_input
                  Hkey_valid_after_data Hkey_in_after_data)
        as (key_owned & heap4 & -> & Hkey_owned_after_key &
            Hkey_elems_after_key & Hcontents_after_key & _);
      cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
           StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
      match goal with
      | Htyped : Memory.typed Memory.Interface key_input = true |- _ =>
          rewrite (same_shape_interface key_input key_owned Htyped
                     (proj1 (proj1 Hkey_owned_after_key)))
      end;
      cbn [orb GoEffects.on_normal];
      close_seq
  end.
  assert (Hbuffer_owned_after_key : owned_or_nil heap4 buffer_owned) by
    (apply (owned_or_nil_contents heap1 heap4 buffer_owned
              ltac:(intro;
                    rewrite Hcontents_after_key, Hcontents_after_data,
                      Hcontents_after_offsets;
                    reflexivity)
              Hbuffer_owned_after_buffer)).
  assert (Hoffsets_owned_after_key : owned_or_nil heap4 offsets_owned) by
    (apply (owned_or_nil_contents heap2 heap4 offsets_owned
              ltac:(intro; rewrite Hcontents_after_key, Hcontents_after_data; reflexivity)
              Hoffsets_owned_after_offsets)).
  assert (Hdata_owned_after_key : owned_or_nil heap4 data_owned) by
    (apply (owned_or_nil_contents heap3 heap4 data_owned
              Hcontents_after_key Hdata_owned_after_data)).
  pose proof (proj1 (proj1 Hbuffer_owned_after_key)).
  pose proof (proj1 (proj1 Hoffsets_owned_after_key)).
  pose proof (proj1 (proj1 Hdata_owned_after_key)).
  repeat progress step_wp_basic.
  apply wp_hseq_step.
  apply wp_hfor_step.
  cbn [GoEffects.inv_lookup].
  match goal with
  | |- context [GoEffects.stmt_eqb ?stmt1 ?stmt2] =>
      replace (GoEffects.stmt_eqb stmt1 stmt2) with true by (vm_compute; reflexivity)
  end.
  split.
  - eexists (List.length heap4), buffer_owned, offsets_owned, data_owned, key_owned,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0, _.
    ssplit; [ reflexivity | rewrite nth_error_snoc; reflexivity | .. ];
      try reflexivity; try assumption; try lia;
      [ apply (owned_or_nil_contents heap4 _ buffer_owned
                 ltac:(intro; apply contents_snoc_record) Hbuffer_owned_after_key)
      | apply (owned_or_nil_contents heap4 _ offsets_owned
                 ltac:(intro; apply contents_snoc_record) Hoffsets_owned_after_key)
      | apply (owned_or_nil_contents heap4 _ data_owned
                 ltac:(intro; apply contents_snoc_record) Hdata_owned_after_key)
      | apply (owned_or_nil_contents heap4 _ key_owned
                 ltac:(intro; apply contents_snoc_record) Hkey_owned_after_key)
      | unfold SliceOps.elements, arg_hview;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        rewrite contents_snoc_record, Hcontents_after_key,
          Hcontents_after_data, Hcontents_after_offsets;
        exact Hbuffer_elems_after_buffer
      | unfold SliceOps.elements, arg_hview in Hoffsets_elems_after_offsets |- *;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        rewrite contents_snoc_record, Hcontents_after_key,
          Hcontents_after_data, Hoffsets_elems_after_offsets;
        match goal with
        | |- SliceOps.hview _ ?slice_value = _ =>
            unfold SliceOps.hview;
            destruct (SliceOps.hdr_opt slice_value) as [[[[? ?] ?] ?]|]
        end;
        [ rewrite Hcontents_after_buffer | ];
        reflexivity
      | unfold SliceOps.elements, arg_hview in Hdata_elems_after_data |- *;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        rewrite contents_snoc_record, Hcontents_after_key, Hdata_elems_after_data;
        match goal with
        | |- SliceOps.hview _ ?slice_value = _ =>
            unfold SliceOps.hview;
            destruct (SliceOps.hdr_opt slice_value) as [[[[? ?] ?] ?]|]
        end;
        [ rewrite Hcontents_after_offsets, Hcontents_after_buffer | ];
        reflexivity
      | unfold SliceOps.elements, arg_hview in Hkey_elems_after_key |- *;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        rewrite contents_snoc_record, Hkey_elems_after_key;
        match goal with
        | |- SliceOps.hview _ ?slice_value = _ =>
            unfold SliceOps.hview;
            destruct (SliceOps.hdr_opt slice_value) as [[[[? ?] ?] ?]|]
        end;
        [ rewrite Hcontents_after_data, Hcontents_after_offsets, Hcontents_after_buffer | ];
        reflexivity
      | intros register_name register_type Hmember;
        repeat destruct Hmember as [Hmember | Hmember];
        try contradiction;
        injection Hmember as <- <-;
        norm_w;
        cbn [H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
        try exact I;
        cbn [Memory.typed];
        try unfold Words.typed;
        cbn [Words.kind_eqb Words.value_kind Words.value_integer andb];
        norm_w;
        reflexivity
      | intros _; split; intros; lia ].
  - intros loop_env loop_heap
      (index_slot & buffer_slice & offsets_slice & data_slice & key_slice &
       section_offset & section_byte_length & section_count & section_stride &
       section_present & section_flags &
       ref_vector_offset & ref_vector_byte_length & ref_vector_count & ref_vector_stride &
       ref_vector_present & ref_vector_flags &
       start_index & key_count & key_offset & string_count & offsets16 & low & high &
       Hindex_lookup & Hindex_slot & Hkey_lookup & Hlow & Hhigh &
       Hbuffer_owned & Hoffsets_owned & Hdata_owned & Hkey_owned &
       Hsection_offset & Hsection_byte_length & Hsection_count & Hsection_stride &
       Href_offset & Href_byte_length & Href_count & Href_stride &
       Hstart_index & Hkey_count & Hkey_offset & Hstring_count &
       Hsection_flags & Href_flags &
       Hbuffer_view & Hoffsets_view & Hdata_view & Hkey_view &
       Hentry_section_offset & Hentry_section_stride & Hentry_ref_offset &
       Hentry_start_index & Hentry_key_count & Hentry_key_offset &
       Hentry_string_count & Hentry_ref_present & Hentry_offsets_u16 &
       Hlow_high & Hhigh_count & Hregister_types & Hsorted_partition) _.
    match type of Hbuffer_view with
    | _ = arg_hview heap ?initial_env _ =>
        set (entry_params := initial_env) in *
    end.
    assert (Hkey_at_eq : arg_key_at heap args = arg_key_at heap entry_params) by
      (unfold arg_key_at, arg_hview, GoEffects.int, GoEffects.bool, entry_params;
       repeat match goal with
       | Harg_lookup : H.lookup _ args = Some _ |- _ => rewrite Harg_lookup
       end;
       cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
       reflexivity).
    assert (Hkey_view_eq :
      arg_hview heap args "key" = arg_hview heap entry_params "key") by
      (unfold arg_hview, entry_params;
       match goal with
       | Harg_key : H.lookup "key" args = Some _ |- _ => rewrite Harg_key
       end;
       cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
       reflexivity).
    cbn [E.eval_expr Core.eval_bin option_map].
    rewrite Hlow, Hhigh.
    cbn [Core.eval_bin option_map].
    destruct (Z.ltb_spec low high) as [Hlow_lt_high | Hlow_ge_high];
      [
      | cbn [GoEffects.on_normal];
        cbv beta;
        apply wp_hreturn_step;
        cbn [E.eval_values E.eval_expr GoEffects.ret_post
             GoEffects.arity GoEffects.spec_post];
        unfold H.values_match, find_sorted_post;
        cbn [andb];
        split;
        [ vm_compute; reflexivity
        | unfold Sem.result_bool_at, Sem.result_int_at,
            GoEffects.result_bool_at, GoEffects.result_int_at,
            Sem.int, GoEffects.int;
          match goal with
          | Hcount_lookup : H.lookup "index.Count" args = Some _ |- _ =>
              rewrite Hcount_lookup
          end;
          rewrite Hkey_at_eq, Hkey_view_eq;
          cbn [nth_error GoEffects.int_of GoEffects.bool_of Words.value_integer];
          unfold entry_params in Hentry_key_count;
          cbn [GoEffects.int H.lookup String.eqb Ascii.eqb Bool.eqb
               GoEffects.int_of Words.value_integer] in Hentry_key_count;
          rewrite Hentry_key_count;
          intros Hsorted;
          destruct (Hsorted_partition Hsorted) as [Hprefix_lt Hsuffix_gt];
          split;
          [ intros Hfound_false; discriminate
          | intros _;
            split;
            [ reflexivity
            | apply (bsearch_absent _ key_count _ low Hprefix_lt);
              intros key_index Hkey_range;
              apply Hsuffix_gt;
              lia ] ] ] ].
    pose proof (quot_2_mid low high ltac:(lia)) as (Hmiddle_range & _).
    set (half_span := Z.quot (high - low) 2) in *.
    set (middle := low + half_span) in *.
    pose proof (proj1 (proj1 Hbuffer_owned)).
    pose proof (proj1 (proj1 Hoffsets_owned)).
    pose proof (proj1 (proj1 Hdata_owned)).
    pose proof (proj1 (proj1 Hkey_owned)).
    in_seq ltac:(
      cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
      eval_call_dispatch;
      rewrite Hlow, Hhigh;
      cbn [Core.eval_bin option_map];
      norm_w;
      unfold GoEffectsExt.swp3;
      cbn [StringOps3.eval Z.eqb];
      unfold StringOps3.vint;
      cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results];
      fold half_span;
      norm_w;
      destruct (assign_reg_typed_ok find_sorted_types loop_env "#t4"
                  (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt half_span))
                  find_sorted_types_nodup Hregister_types
                  ltac:(repeat (try (left; reflexivity); right)) I
                  ltac:(cbn [Memory.typed]; norm_w; reflexivity))
        as [_ [Hassign_half Htypes_half]];
      rewrite Hassign_half;
      clear Hregister_types;
      rename Htypes_half into Hregister_types;
      cbn [GoEffects.on_normal]).
    step_find_sorted_reg Hregister_types.
    step_bsearch_alloc find_sorted_types find_sorted_types_nodup "#t6" Hregister_types.
    assert (Hindex_slot_alloc :
      nth_error (loop_heap ++ [Memory.Object ski_type (Memory.zero ski_type)])%list
        index_slot =
      Some (Memory.Object ski_type
        (ski_rec buffer_slice offsets_slice data_slice
          section_offset section_byte_length section_count section_stride
          section_present section_flags
          ref_vector_offset ref_vector_byte_length ref_vector_count ref_vector_stride
          ref_vector_present ref_vector_flags
          start_index key_count key_offset string_count offsets16))) by
      (apply nth_error_app_some; exact Hindex_slot).
    step_find_sorted_reg Hregister_types.
    step_bsearch_store_ski.
    repeat progress step_find_sorted_reg Hregister_types.
    open_user_call.
    cbn [GoEffects.ret_hyp GoEffects.arity EntryHeap.with_entry
         find_sorted_specs String.eqb Ascii.eqb Bool.eqb
         internal_key_at_spec GoEffects.spec_pre GoEffects.spec_post].
    split;
      [ eexists buffer_slice, offsets_slice, data_slice,
          section_offset, section_byte_length, section_count, section_stride,
          section_present, section_flags,
          ref_vector_offset, ref_vector_byte_length, ref_vector_count, ref_vector_stride,
          ref_vector_present, ref_vector_flags,
          start_index, key_count, key_offset, string_count, offsets16, middle;
        ssplit;
          try reflexivity; try assumption; try lia;
        [ apply (owned_or_nil_contents loop_heap _ buffer_slice
                   ltac:(intro; apply contents_snoc_record) Hbuffer_owned)
        | apply (owned_or_nil_contents loop_heap _ offsets_slice
                   ltac:(intro; apply contents_snoc_record) Hoffsets_owned)
        | apply (owned_or_nil_contents loop_heap _ data_slice
                   ltac:(intro; apply contents_snoc_record) Hdata_owned)
        | apply GoEffectsExt.scalar_valid_int64_ext; unfold Core.int64_half; lia ]
      | ].
    intros key_results heap_after_key Hkey_post Hkey_match.
    destruct (Hkey_post buffer_slice offsets_slice data_slice
                section_offset section_stride ref_vector_offset
                start_index key_count key_offset string_count
                ref_vector_present offsets16 middle
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
      as (candidate_slice & -> & Hcandidate_owned & _ & Hcandidate_elems &
          Hcontents_after_key_at & Hslot_after_key).
    cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results].
    destruct (assign_reg_typed_ok find_sorted_types _ "#t5" Memory.Interface
                candidate_slice find_sorted_types_nodup Hregister_types
                ltac:(repeat (try (left; reflexivity); right)) I
                (proj1 (proj1 Hcandidate_owned)))
      as [_ [Hassign_key Htypes_key]].
    rewrite Hassign_key.
    clear Hassign_key Hregister_types.
    rename Htypes_key into Hregister_types.
    cbn [GoEffects.on_normal].
    cbv beta.
    open_seq.
    cbn [GoEffectsExt.wp E.eval_values E.eval_expr].
    eval_call_dispatch.
    norm_w.
    rewrite Hkey_lookup.
    cbv iota.
    unfold GoEffectsExt.swp5.
    intro.
    cbn [SliceOps.eval].
    unfold SliceOps.vint.
    cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results].
    assert (Hmiddle_elems :
      SliceOps.elements heap_after_key (SliceOps.hdr_raw candidate_slice) =
      arg_key_at heap entry_params middle) by
      (rewrite Hcandidate_elems;
       unfold arg_key_at;
       rewrite Hentry_section_offset, Hentry_section_stride, Hentry_ref_offset,
         Hentry_start_index, Hentry_key_count, Hentry_key_offset,
         Hentry_string_count, Hentry_ref_present, Hentry_offsets_u16,
         <- Hbuffer_view, <- Hoffsets_view, <- Hdata_view;
       unfold SliceOps.elements, ski_rec;
       rewrite !contents_snoc_record;
       reflexivity).
    assert (Htarget_elems :
      SliceOps.elements heap_after_key (SliceOps.hdr_raw key_slice) =
      arg_hview heap entry_params "key") by
      (unfold SliceOps.elements;
       rewrite Hcontents_after_key_at;
       unfold ski_rec;
       rewrite contents_snoc_record;
       exact Hkey_view).
    rewrite Hmiddle_elems, Htarget_elems.
    set (comparison := SliceOps.lex_compare _ _) in *.
    pose proof (lex_compare_range
                  (arg_key_at heap entry_params middle)
                  (arg_hview heap entry_params "key")).
    destruct (assign_reg_typed_ok find_sorted_types _ "#t28"
                (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt comparison))
                find_sorted_types_nodup Hregister_types
                ltac:(repeat (try (left; reflexivity); right)) I
                ltac:(cbn [Memory.typed]; norm_w; reflexivity))
      as [_ [Hassign_cmp Htypes_cmp]].
    rewrite Hassign_cmp.
    clear Hassign_cmp Hregister_types.
    rename Htypes_cmp into Hregister_types.
    cbn [GoEffects.on_normal].
    close_seq.
    step_find_sorted_reg Hregister_types.
    open_wp_if.
    norm_w.
    destruct (Z.eqb_spec comparison 0) as [Hcmp_zero | Hcmp_nonzero];
      [ apply wp_hreturn_step;
        cbn [E.eval_values E.eval_expr GoEffects.ret_post
             GoEffects.arity GoEffects.spec_post];
        unfold H.values_match, find_sorted_post;
        cbn [andb];
        norm_w;
        split;
        [ cbn [Memory.typed andb]; norm_w; reflexivity
        | unfold Sem.result_bool_at, Sem.result_int_at,
            GoEffects.result_bool_at, GoEffects.result_int_at,
            Sem.int, GoEffects.int;
          match goal with
          | Hcount_lookup : H.lookup "index.Count" args = Some _ |- _ =>
              rewrite Hcount_lookup
          end;
          rewrite Hkey_at_eq, Hkey_view_eq;
          cbn [nth_error GoEffects.int_of GoEffects.bool_of Words.value_integer];
          unfold entry_params in Hentry_key_count;
          cbn [GoEffects.int H.lookup String.eqb Ascii.eqb Bool.eqb
               GoEffects.int_of Words.value_integer] in Hentry_key_count;
          rewrite Hentry_key_count;
          intros _;
          split;
          [ intros _;
            split;
            [ lia
            | apply SliceOps.lex_compare_eq_0_iff; exact Hcmp_zero ]
          | intros Hnot_found_true; discriminate ] ]
      | ].
    apply wp_hskip_step.
    cbn [GoEffects.on_normal].
    open_wp_if.
    norm_w.
    destruct (Z.ltb_spec comparison 0) as [Hcmp_lt | Hcmp_gt];
      [ step_bsearch_update_bound find_sorted_types find_sorted_types_nodup
          Hregister_types;
        exists index_slot, buffer_slice, offsets_slice, data_slice, key_slice,
          section_offset, section_byte_length, section_count, section_stride,
          section_present, section_flags,
          ref_vector_offset, ref_vector_byte_length, ref_vector_count, ref_vector_stride,
          ref_vector_present, ref_vector_flags,
          start_index, key_count, key_offset, string_count, offsets16,
          (middle + 1), high;
        ssplit; norm_w;
          try assumption; try reflexivity; try lia;
        [ apply Hslot_after_key, nth_error_app_some, Hindex_slot | .. ];
        first
        [ apply (owned_or_nil_contents loop_heap heap_after_key buffer_slice
                   ltac:(intro; rewrite Hcontents_after_key_at; apply contents_snoc_record)
                   Hbuffer_owned)
        | apply (owned_or_nil_contents loop_heap heap_after_key offsets_slice
                   ltac:(intro; rewrite Hcontents_after_key_at; apply contents_snoc_record)
                   Hoffsets_owned)
        | apply (owned_or_nil_contents loop_heap heap_after_key data_slice
                   ltac:(intro; rewrite Hcontents_after_key_at; apply contents_snoc_record)
                   Hdata_owned)
        | apply (owned_or_nil_contents loop_heap heap_after_key key_slice
                   ltac:(intro; rewrite Hcontents_after_key_at; apply contents_snoc_record)
                   Hkey_owned)
        | unfold SliceOps.elements;
          rewrite Hcontents_after_key_at;
          unfold ski_rec;
          rewrite contents_snoc_record;
          first [ exact Hbuffer_view | exact Hoffsets_view | exact Hdata_view ]
        | intros Hsorted;
          destruct (Hsorted_partition Hsorted) as [_ Hpartition_right];
          exact (conj
            (bsearch_step_lt (arg_key_at heap entry_params) key_count
               (arg_hview heap entry_params "key") middle Hsorted ltac:(lia) Hcmp_lt)
            Hpartition_right) ]
      | step_bsearch_update_bound find_sorted_types find_sorted_types_nodup
          Hregister_types;
        exists index_slot, buffer_slice, offsets_slice, data_slice, key_slice,
          section_offset, section_byte_length, section_count, section_stride,
          section_present, section_flags,
          ref_vector_offset, ref_vector_byte_length, ref_vector_count, ref_vector_stride,
          ref_vector_present, ref_vector_flags,
          start_index, key_count, key_offset, string_count, offsets16,
          low, middle;
        ssplit; norm_w;
          try assumption; try reflexivity; try lia;
        [ apply Hslot_after_key, nth_error_app_some, Hindex_slot | .. ];
        first
        [ apply (owned_or_nil_contents loop_heap heap_after_key buffer_slice
                   ltac:(intro; rewrite Hcontents_after_key_at; apply contents_snoc_record)
                   Hbuffer_owned)
        | apply (owned_or_nil_contents loop_heap heap_after_key offsets_slice
                   ltac:(intro; rewrite Hcontents_after_key_at; apply contents_snoc_record)
                   Hoffsets_owned)
        | apply (owned_or_nil_contents loop_heap heap_after_key data_slice
                   ltac:(intro; rewrite Hcontents_after_key_at; apply contents_snoc_record)
                   Hdata_owned)
        | apply (owned_or_nil_contents loop_heap heap_after_key key_slice
                   ltac:(intro; rewrite Hcontents_after_key_at; apply contents_snoc_record)
                   Hkey_owned)
        | unfold SliceOps.elements;
          rewrite Hcontents_after_key_at;
          unfold ski_rec;
          rewrite contents_snoc_record;
          first [ exact Hbuffer_view | exact Hoffsets_view | exact Hdata_view ]
        | intros Hsorted;
          destruct (Hsorted_partition Hsorted) as [Hpartition_left _];
          exact (conj
            Hpartition_left
            (bsearch_step_gt (arg_key_at heap entry_params) key_count
               (arg_hview heap entry_params "key") middle Hsorted ltac:(lia)
               ltac:(change (0 < comparison); lia))) ] ].
Qed.

(**
  [FindStringKeyBytes_sorted] proves the sorted exact-lookup postcondition for
  [FindStringKeyBytes].
*)
Theorem FindStringKeyBytes_sorted :
  forall input output,
    subject_pre input ->
    subject_returns input output ->
    find_sorted_post (fst input) (snd input) (fst output) (snd output).
Proof.
  intros [args entry_heap] [result exit_heap] Hpre Hrun.
  exact (proj1 find_sorted_all args entry_heap result exit_heap Hpre Hrun).
Qed.

(**
  [FindStringKeyBytes_sorted_nonvacuous] witnesses a valid zero-valued entry
  state on which [FindStringKeyBytes] terminates cleanly.
*)
Theorem FindStringKeyBytes_sorted_nonvacuous : subject_nonvacuous.
Proof.
  exists (zero_search_args, []).
  destruct (subject_run 200 (zero_search_args, [])) as [outcome|] eqn:Hrun;
    [ exists outcome;
      split;
      [ unfold subject_pre, zero_search_args;
        cbn;
        ssplit;
          try exact I; try lia;
          try (right; reflexivity); try constructor
      | exact (subject_run_sound 200 _ _ Hrun) ]
    | vm_compute in Hrun; discriminate ].
Qed.

(**
  [FindStringKeyBytes_sorted_nostuck] proves that [FindStringKeyBytes] never
  gets stuck from any valid entry state.
*)
Theorem FindStringKeyBytes_sorted_nostuck : subject_safe.
Proof.
  exact (proj2 (proj2 find_sorted_all)).
Qed.
