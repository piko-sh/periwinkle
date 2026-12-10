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
From RocqHopper.Profiles.Go Require Import GoEffectsTotal.
From RH.Subjects.proofs.wire.FindStringKeyBytes Require Import
  FindStringKeyBytes_contract_subject.
From Proofs.proofs.wire Require Import
  SearchHelpers SearchCore SearchStep SearchKeyAtStep SearchBSearch.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [find_bytes_pre] states the entry precondition for [FindStringKeyBytes],
  bounding section flags and registering the three index slices and lookup
  [key].

  Takes [args] ([Sem.args]) which maps entry parameter names to values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
*)
Local Definition find_bytes_pre (args : Sem.args) (heap : Memory.heap) : Prop :=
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
  Sem.slice_in heap args "index.StringData" 0 256 /\
  Sem.slice_reg heap args "key" /\
  RecordValues.slice_register heap args "key" /\
  Sem.slice_in heap args "key" 0 256.

(**
  [find_bytes_post] states the contract postcondition for [FindStringKeyBytes]:
  a not-found result returns index [0], and a found result lies within
  [[0, index.Count)].

  Takes [args] ([Sem.args]) which maps entry parameter names to values.
  Takes [_] ([Memory.heap]) which is the unused entry heap.
  Takes [result] ([Sem.result]) which holds the returned index and found flag.
  Takes [_] ([Memory.heap]) which is the unused exit heap.
*)
Local Definition find_bytes_post
    (args : Sem.args) (_ : Memory.heap) (result : Sem.result) (_ : Memory.heap) : Prop :=
  (~ Sem.result_bool_at 1 result = true -> Sem.result_int_at 0 result = 0) /\
  (Sem.result_bool_at 1 result = true ->
    Sem.result_int_at 0 result >= 0 /\
    Sem.result_int_at 0 result < RSE.wrap_s 64 (Sem.int args "index.Count")).

(**
  [find_bytes_specs] supplies internal specifications for [stringKeyBytesAt]
  and [lookupSplitSlabBytes].
*)
Local Definition find_bytes_specs : string -> GoEffects.spec :=
  fun callee =>
    if String.eqb callee "stringKeyBytesAt"
    then internal_key_at_spec
    else if String.eqb callee "lookupSplitSlabBytes"
         then internal_lookup_spec
         else GoEffects.no_spec.

(**
  [find_bytes_types] lists the local registers assigned inside the
  binary-search loop of [FindStringKeyBytes] together with their memory types.
*)
Local Definition find_bytes_types : list (string * Memory.mem_type) :=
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
  [find_bytes_types_nodup] proves that all register names in [find_bytes_types]
  are distinct.
*)
Local Lemma find_bytes_types_nodup : NoDup (map fst find_bytes_types).
Proof.
  repeat constructor; cbn; intuition discriminate.
Qed.

(**
  [find_bytes_invariant] states the binary-search loop invariant for
  [FindStringKeyBytes], maintaining index heap layout, owned slices, and
  [0 <= low <= high <= keyCount].

  Takes [entry_env] ([E.env]) which is the entry parameter environment.
  Takes [_] ([Memory.heap]) which is the unused entry heap.
  Takes [local_env] ([E.env]) which is the current local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Definition find_bytes_invariant
    (entry_env : E.env) (_ : Memory.heap) (local_env : E.env) (heap : Memory.heap) : Prop :=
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
    H.lookup "index.Count" entry_env =
      Some (Memory.WordValue (Words.Word Words.Uint32 key_count)) /\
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
    0 <= low <= high /\
    high <= key_count /\
    reg_typed_map find_bytes_types local_env.

(**
  [find_bytes_invariants] registers [find_bytes_invariant] for the single
  binary-search loop of [FindStringKeyBytes].
*)
Local Definition find_bytes_invariants
    : string -> E.env -> Memory.heap -> GoEffects.invariants :=
  fun fn entry_env entry_heap =>
    if String.eqb fn "FindStringKeyBytes"
    then [(Sem.loop_of body "FindStringKeyBytes" 0,
           find_bytes_invariant entry_env entry_heap)]
    else [].

(**
  [find_bytes_ranks] assigns strictly decreasing call ranks from
  [FindStringKeyBytes] through [stringKeyBytesAt] to [lookupSplitSlabBytes].
*)
Local Definition find_bytes_ranks : string -> GoEffectsTotal.rank :=
  fun callee =>
    if String.eqb callee "FindStringKeyBytes"
    then GoEffectsTotal.Rank 2 (fun _ _ => 0)
    else if String.eqb callee "stringKeyBytesAt"
         then GoEffectsTotal.Rank 1 (fun _ _ => 0)
         else GoEffectsTotal.no_rank.

(**
  [find_bytes_measures] supplies the decreasing loop measure [high - low] for
  [FindStringKeyBytes].
*)
Local Definition find_bytes_measures : string -> E.env -> GoEffectsTotal.measures :=
  fun fn _ =>
    if String.eqb fn "FindStringKeyBytes"
    then [(Sem.loop_of body "FindStringKeyBytes" 0,
           fun local_env _ =>
             Sem.local_int local_env "high" - Sem.local_int local_env "low")]
    else [].

(**
  [find_bytes_term_invariants] registers [bsearch_term_inv] for proving
  termination of [FindStringKeyBytes].
*)
Local Definition find_bytes_term_invariants : string -> E.env -> GoEffects.invariants :=
  fun fn _ =>
    if String.eqb fn "FindStringKeyBytes"
    then [(Sem.loop_of body "FindStringKeyBytes" 0, bsearch_term_inv)]
    else [].

(**
  [step_find_bytes_reg] advances one loop register assignment or struct field
  load in [FindStringKeyBytes] while preserving [find_bytes_types].

  Takes [Hregister_types] ([ident]) which names the [reg_typed_map] hypothesis.
*)
Local Ltac step_find_bytes_reg Hregister_types :=
  step_bsearch_reg find_bytes_types find_bytes_types_nodup Hregister_types.

(**
  [find_bytes_all] proves contract correctness, panic-freedom, and progress for
  [FindStringKeyBytes] in one verification pass.
*)
Local Lemma find_bytes_all :
  EntryHeap.holds body find_bytes_pre find_bytes_post /\
  EntryHeap.never_panics body find_bytes_pre /\
  EntryHeap.never_stuck body find_bytes_pre.
Proof.
  apply (entry_all_of_vc body find_bytes_pre find_bytes_post
           find_bytes_specs find_bytes_invariants);
    [ exact body_wf | ].
  cbn [GoEffectsExt.program_vc_h GoEffects.program body Sem.mk_func
       exported_program E.functions].
  split;
    [
    | split;
        [ unfold body, exported_entry, find_bytes_specs;
          solve_internal_key_at_vc
        | split;
            [ unfold body, exported_entry, find_bytes_specs;
              solve_internal_lookup_vc
            | exact I ] ] ].
  unfold GoEffectsExt.fn_vc_h, EntryHeap.with_entry, find_bytes_invariants.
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
        as (data_owned & heap3 & -> & Hdata_owned_after_data & _ & Hcontents_after_data & _);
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
        as (key_owned & heap4 & -> & Hkey_owned_after_key & _ & Hcontents_after_key & _);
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
        reflexivity ].
  - intros loop_env loop_heap
      (index_slot & buffer_slice & offsets_slice & data_slice & key_slice &
       section_offset & section_byte_length & section_count & section_stride &
       section_present & section_flags &
       ref_vector_offset & ref_vector_byte_length & ref_vector_count & ref_vector_stride &
       ref_vector_present & ref_vector_flags &
       start_index & key_count & key_offset & string_count & offsets16 & low & high &
       Hindex_lookup & Hindex_slot & Hkey_lookup & Hlow & Hhigh & Hcount_entry &
       Hbuffer_owned & Hoffsets_owned & Hdata_owned & Hkey_owned &
       Hsection_offset & Hsection_byte_length & Hsection_count & Hsection_stride &
       Href_offset & Href_byte_length & Href_count & Href_stride &
       Hstart_index & Hkey_count & Hkey_offset & Hstring_count &
       Hsection_flags & Href_flags & Hlow_high & Hhigh_count & Hregister_types) _.
    cbn [H.lookup String.eqb Ascii.eqb Bool.eqb] in Hcount_entry.
    injection Hcount_entry as ->.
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
        unfold H.values_match, find_bytes_post;
        cbn [andb];
        split;
        [ vm_compute; reflexivity
        | unfold Sem.result_bool_at, Sem.result_int_at,
            GoEffects.result_bool_at, GoEffects.result_int_at;
          cbn;
          split; intros; [ reflexivity | discriminate ] ] ].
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
      destruct (assign_reg_typed_ok find_bytes_types loop_env "#t4"
                  (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt half_span))
                  find_bytes_types_nodup Hregister_types
                  ltac:(repeat (try (left; reflexivity); right)) I
                  ltac:(cbn [Memory.typed]; norm_w; reflexivity))
        as [_ [Hassign_half Htypes_half]];
      rewrite Hassign_half;
      clear Hregister_types;
      rename Htypes_half into Hregister_types;
      cbn [GoEffects.on_normal]).
    step_find_bytes_reg Hregister_types.
    step_bsearch_alloc find_bytes_types find_bytes_types_nodup "#t6" Hregister_types.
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
    step_find_bytes_reg Hregister_types.
    step_bsearch_store_ski.
    repeat progress step_find_bytes_reg Hregister_types.
    open_user_call.
    cbn [GoEffects.ret_hyp GoEffects.arity EntryHeap.with_entry
         find_bytes_specs String.eqb Ascii.eqb Bool.eqb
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
      as (candidate_slice & -> & Hcandidate_owned & _ & _ &
          Hcontents_after_key_at & Hslot_after_key).
    cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results].
    destruct (assign_reg_typed_ok find_bytes_types _ "#t5" Memory.Interface
                candidate_slice find_bytes_types_nodup Hregister_types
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
    set (comparison := SliceOps.lex_compare _ _) in *.
    pose proof (lex_compare_range
                  (SliceOps.elements heap_after_key (SliceOps.hdr_raw candidate_slice))
                  (SliceOps.elements heap_after_key (SliceOps.hdr_raw key_slice))).
    destruct (assign_reg_typed_ok find_bytes_types _ "#t28"
                (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt comparison))
                find_bytes_types_nodup Hregister_types
                ltac:(repeat (try (left; reflexivity); right)) I
                ltac:(cbn [Memory.typed]; norm_w; reflexivity))
      as [_ [Hassign_cmp Htypes_cmp]].
    rewrite Hassign_cmp.
    clear Hassign_cmp Hregister_types.
    rename Htypes_cmp into Hregister_types.
    cbn [GoEffects.on_normal].
    close_seq.
    step_find_bytes_reg Hregister_types.
    open_wp_if.
    norm_w.
    destruct (Z.eqb_spec comparison 0) as [-> | Hcmp_nonzero];
      [ apply wp_hreturn_step;
        cbn [E.eval_values E.eval_expr GoEffects.ret_post
             GoEffects.arity GoEffects.spec_post];
        unfold H.values_match, find_bytes_post;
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
          cbn [nth_error GoEffects.int_of GoEffects.bool_of Words.value_integer];
          split;
          [ intros Hnot_found; exfalso; apply Hnot_found; reflexivity
          | intros _;
            rewrite RSE.wrap_s_id by
              (unfold RSE.in_signed, RSE.half; cbn [Z.pow Z.pow_pos Pos.iter]; lia);
            lia ] ]
      | ].
    apply wp_hskip_step.
    cbn [GoEffects.on_normal].
    open_wp_if.
    norm_w.
    destruct (Z.ltb_spec comparison 0);
      [ step_bsearch_update_bound find_bytes_types find_bytes_types_nodup
          Hregister_types;
        exists index_slot, buffer_slice, offsets_slice, data_slice, key_slice,
          section_offset, section_byte_length, section_count, section_stride,
          section_present, section_flags,
          ref_vector_offset, ref_vector_byte_length, ref_vector_count, ref_vector_stride,
          ref_vector_present, ref_vector_flags,
          start_index, key_count, key_offset, string_count, offsets16,
          (middle + 1), high
      | step_bsearch_update_bound find_bytes_types find_bytes_types_nodup
          Hregister_types;
        exists index_slot, buffer_slice, offsets_slice, data_slice, key_slice,
          section_offset, section_byte_length, section_count, section_stride,
          section_present, section_flags,
          ref_vector_offset, ref_vector_byte_length, ref_vector_count, ref_vector_stride,
          ref_vector_present, ref_vector_flags,
          start_index, key_count, key_offset, string_count, offsets16,
          low, middle ];
      (ssplit; norm_w;
         try assumption; try reflexivity; try lia;
       [ apply Hslot_after_key, nth_error_app_some, Hindex_slot
       | apply (owned_or_nil_contents loop_heap heap_after_key buffer_slice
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
                  Hkey_owned) ]).
Qed.

(**
  [FindStringKeyBytes_contract] proves the exported contract, panic-freedom,
  and termination obligations for [FindStringKeyBytes].
*)
Theorem FindStringKeyBytes_contract : subject_goal.
Proof.
  unfold subject_goal.
  ssplit;
    [ intros args entry_heap result exit_heap Hpre Hrun;
      exact (proj1 (proj1 find_bytes_all args entry_heap result exit_heap Hpre Hrun))
    | intros args entry_heap result exit_heap Hpre Hrun;
      exact (proj2 (proj1 find_bytes_all args entry_heap result exit_heap Hpre Hrun))
    | exact (proj1 (proj2 find_bytes_all))
    | ].
  unfold goal_3.
  apply (GoEffectsTotal.terminates_from_heap_of_tvc body _ (fun _ => GoEffects.no_spec)
           find_bytes_term_invariants find_bytes_measures find_bytes_ranks).
  cbn [GoEffectsTotal.tprogram_vc GoEffects.program body Sem.mk_func
       exported_program E.functions].
  split;
    [ unfold find_bytes_term_invariants, find_bytes_measures, find_bytes_ranks;
      prove_bsearch_term_entry
    | split;
        [ unfold GoEffectsTotal.tfn_vc, EntryHeap.with_entry,
            find_bytes_term_invariants, find_bytes_measures, find_bytes_ranks;
          cbn [GoEffects.entry body Sem.mk_func exported_entry GoEffects.spec_post
               GoEffects.no_spec GoEffects.Spec E.parameters E.function_results
               E.body E.result_slots String.eqb Ascii.eqb Bool.eqb
               GoEffectsTotal.rank_level GoEffectsTotal.rank_measure];
          split; [ reflexivity | ];
          intros;
          eapply (twp_no_touch_ext _ _ _ _ _ _ _ []);
            [ vm_compute; reflexivity
            | solve_twp_no_touch_pre
            | intros; exact I
            | intros; exact I ]
        | split;
            [ unfold GoEffectsTotal.tfn_vc, EntryHeap.with_entry,
                find_bytes_term_invariants, find_bytes_measures, find_bytes_ranks;
              cbn [GoEffects.entry body Sem.mk_func exported_entry GoEffects.spec_post
                   GoEffects.no_spec GoEffects.Spec E.parameters E.function_results
                   E.body E.result_slots String.eqb Ascii.eqb Bool.eqb
                   GoEffectsTotal.rank_level GoEffectsTotal.rank_measure];
              split; [ reflexivity | ];
              intros;
              eapply (twp_no_touch_ext _ _ _ _ _ _ _ []);
                [ vm_compute; reflexivity
                | solve_twp_no_touch_pre
                | intros; exact I
                | intros; exact I ]
            | exact I ] ] ].
Qed.

(**
  [FindStringKeyBytes_contract_nostuck] proves that [FindStringKeyBytes] never
  gets stuck from any valid entry state.
*)
Theorem FindStringKeyBytes_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 find_bytes_all)).
Qed.
