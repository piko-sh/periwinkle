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
From RH.Subjects.proofs.wire.DirectorySearch Require Import
  findSectionDescriptorIndex_contract_subject.
From Proofs.proofs.wire Require Import
  SearchHelpers SearchCore SearchStep SearchKeyAtStep.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [directory_pre] states the entry precondition for [findSectionDescriptorIndex],
  bounding [section_count] and [section_id] to 16 bits and registering [buffer].

  Takes [args] ([Sem.args]) which maps parameter names to entry values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
*)
Local Definition directory_pre (args : Sem.args) (heap : Memory.heap) : Prop :=
  True /\
  (0 <= Sem.int args "sectionCount" < 65536) /\
  (0 <= Sem.int args "sectionID" < 65536) /\
  Sem.slice_reg heap args "buffer" /\
  RecordValues.slice_register heap args "buffer" /\
  Sem.slice_in heap args "buffer" 0 256.

(**
  [directory_post] states the contract postcondition for
  [findSectionDescriptorIndex], covering the not-found zero index, bounds
  checks, and matched descriptor bytes.

  Takes [args] ([Sem.args]) which maps parameter names to entry values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [result] ([Sem.result]) which holds the returned index and found flag.
  Takes [_] ([Memory.heap]) which is the unused exit heap.
*)
Local Definition directory_post
    (args : Sem.args) (heap : Memory.heap)
    (result : Sem.result) (_ : Memory.heap) : Prop :=
  (~ Sem.result_bool_at 1 result = true ->
   Sem.result_int_at 0 result = 0) /\
  (Sem.result_bool_at 1 result = true ->
   Sem.result_int_at 0 result < RSE.wrap_u 32 (Sem.int args "sectionCount")) /\
  (Sem.result_bool_at 1 result = true ->
   RSE.wrap_u 64 (Sem.int args "headerSize") +
   RSE.wrap_u 64 (Sem.result_int_at 0 result) * 16 + 16 <=
   RSE.wrap_u 64 (RSE.length (Sem.hseq heap args "buffer"))) /\
  (Sem.result_bool_at 1 result = true ->
   (0 <= RSE.wrap_u 64 (Sem.int args "headerSize") +
         RSE.wrap_u 64 (Sem.result_int_at 0 result) * 16 + 2 <
    RSE.length (Sem.hseq heap args "buffer")) /\
   RSE.wrap_u 16
     (RSE.index (Sem.hseq heap args "buffer")
        (RSE.wrap_u 64 (Sem.int args "headerSize") +
         RSE.wrap_u 64 (Sem.result_int_at 0 result) * 16 + 2)) =
   Z.land (Sem.int args "sectionID") 255) /\
  (Sem.result_bool_at 1 result = true ->
   (0 <= RSE.wrap_u 64 (Sem.int args "headerSize") +
         RSE.wrap_u 64 (Sem.result_int_at 0 result) * 16 + 2 + 1 <
    RSE.length (Sem.hseq heap args "buffer")) /\
   RSE.wrap_u 16
     (RSE.index (Sem.hseq heap args "buffer")
        (RSE.wrap_u 64 (Sem.int args "headerSize") +
         RSE.wrap_u 64 (Sem.result_int_at 0 result) * 16 + 2 + 1)) =
   Z.shiftr (Sem.int args "sectionID") 8).

(**
  [directory_types] maps every local register updated inside the binary-search
  loop of [findSectionDescriptorIndex] to its memory type.
*)
Local Definition directory_types : list (string * Memory.mem_type) :=
  [("#t1", Memory.Scalar Core.TBool);
   ("#t2", Memory.Word Words.Uint32);
   ("#t3", Memory.Word Words.Uint32);
   ("middle", Memory.Word Words.Uint32);
   ("#t4", Memory.Word Words.Uint64);
   ("#t5", Memory.Word Words.Uint64);
   ("#t6", Memory.Word Words.Uint64);
   ("#t7", Memory.Word Words.Uint64);
   ("#t8", Memory.Word Words.Uint64);
   ("#t9", Memory.Scalar Core.TInt);
   ("#t10", Memory.Word Words.Uint64);
   ("#t11", Memory.Word Words.Uint64);
   ("#t12", Memory.Word Words.Uint64);
   ("#t13", Memory.Scalar Core.TBool);
   ("#t14", Memory.Scalar Core.TInt);
   ("#t15", Memory.Scalar Core.TInt);
   ("#t16", Memory.Interface);
   ("entry", Memory.Interface);
   ("#t17", Memory.Scalar Core.TInt);
   ("#t18", Memory.Scalar Core.TInt);
   ("#t19", Memory.Interface);
   ("#t20", Memory.Word Words.Uint32);
   ("identifier", Memory.Word Words.Uint32);
   ("#t21", Memory.Scalar Core.TBool);
   ("#t22", Memory.Word Words.Uint32);
   ("#t23", Memory.Scalar Core.TBool);
   ("low", Memory.Word Words.Uint32);
   ("high", Memory.Word Words.Uint32)].

(**
  [directory_types_nodup] proves that [directory_types] lists each register
  name at most once.
*)
Local Lemma directory_types_nodup : NoDup (map fst directory_types).
Proof.
  repeat constructor; cbn; intuition discriminate.
Qed.

(**
  [directory_invariant] is the safety and correctness loop invariant for the
  binary search in [findSectionDescriptorIndex].

  Takes [entry_env] ([E.env]) which is the entry environment.
  Takes [entry_heap] ([Memory.heap]) which is the entry memory heap.
  Takes [loop_env] ([E.env]) which is the current loop environment.
  Takes [loop_heap] ([Memory.heap]) which is the current loop memory heap.
*)
Local Definition directory_invariant
    (entry_env : E.env) (entry_heap : Memory.heap)
    (loop_env : E.env) (loop_heap : Memory.heap) : Prop :=
  exists buffer_value header_size section_count section_id low high,
    H.lookup "buffer" loop_env = Some buffer_value /\
    H.lookup "headerSize" loop_env =
      Some (Memory.WordValue (Words.Word Words.Uint32 header_size)) /\
    H.lookup "sectionCount" loop_env =
      Some (Memory.WordValue (Words.Word Words.Uint32 section_count)) /\
    H.lookup "sectionID" loop_env =
      Some (Memory.WordValue (Words.Word Words.Uint32 section_id)) /\
    H.lookup "low" loop_env =
      Some (Memory.WordValue (Words.Word Words.Uint32 low)) /\
    H.lookup "high" loop_env =
      Some (Memory.WordValue (Words.Word Words.Uint32 high)) /\
    H.lookup "headerSize" entry_env =
      Some (Memory.WordValue (Words.Word Words.Uint32 header_size)) /\
    H.lookup "sectionCount" entry_env =
      Some (Memory.WordValue (Words.Word Words.Uint32 section_count)) /\
    H.lookup "sectionID" entry_env =
      Some (Memory.WordValue (Words.Word Words.Uint32 section_id)) /\
    (forall entry_buffer,
       H.lookup "buffer" entry_env = Some entry_buffer ->
       SliceOps.elements loop_heap (SliceOps.hdr_raw buffer_value) =
       SliceOps.hview entry_heap entry_buffer) /\
    byte_slice_ok loop_heap buffer_value /\
    0 <= header_size < 4294967296 /\
    0 <= section_count < 65536 /\
    0 <= section_id < 65536 /\
    0 <= low <= high /\
    high <= section_count /\
    reg_typed_map directory_types loop_env.

(**
  [directory_invariants] attaches [directory_invariant] to the sole loop of
  [findSectionDescriptorIndex].
*)
Local Definition directory_invariants
    : string -> E.env -> Memory.heap -> GoEffects.invariants :=
  fun function_name entry_env entry_heap =>
    if String.eqb function_name "findSectionDescriptorIndex"
    then [(Sem.loop_of body "findSectionDescriptorIndex" 0,
           directory_invariant entry_env entry_heap)]
    else [].

(**
  [directory_ranks] assigns call rank 1 to [findSectionDescriptorIndex] for the
  termination proof.
*)
Local Definition directory_ranks : string -> GoEffectsTotal.rank :=
  fun function_name =>
    if String.eqb function_name "findSectionDescriptorIndex"
    then GoEffectsTotal.Rank 1 (fun _ _ => 0)
    else GoEffectsTotal.no_rank.

(**
  [directory_measures] attaches the decreasing search-window measure
  [high - low] to the binary-search loop of [findSectionDescriptorIndex].
*)
Local Definition directory_measures : string -> E.env -> GoEffectsTotal.measures :=
  fun function_name _ =>
    if String.eqb function_name "findSectionDescriptorIndex"
    then [(Sem.loop_of body "findSectionDescriptorIndex" 0,
           fun loop_env _ =>
             Sem.local_int loop_env "high" - Sem.local_int loop_env "low")]
    else [].

(**
  [directory_term_invariant] tracks the uint32 bounds on [low] and [high]
  required by the termination proof of [findSectionDescriptorIndex].

  Takes [loop_env] ([E.env]) which is the current loop environment.
  Takes [_] ([Memory.heap]) which is the unused loop memory heap.
*)
Local Definition directory_term_invariant (loop_env : E.env) (_ : Memory.heap) : Prop :=
  exists low high,
    H.lookup "low" loop_env = Some (Memory.WordValue (Words.Word Words.Uint32 low)) /\
    H.lookup "high" loop_env = Some (Memory.WordValue (Words.Word Words.Uint32 high)) /\
    0 <= low <= high /\
    high < 65536.

(**
  [directory_term_invariants] attaches [directory_term_invariant] to the loop
  of [findSectionDescriptorIndex] for [GoEffectsTotal.terminates_from_heap_of_tvc].
*)
Local Definition directory_term_invariants
    : string -> E.env -> GoEffects.invariants :=
  fun function_name _ =>
    if String.eqb function_name "findSectionDescriptorIndex"
    then [(Sem.loop_of body "findSectionDescriptorIndex" 0, directory_term_invariant)]
    else [].

(**
  [step_directory] advances one straight-line loop statement in
  [findSectionDescriptorIndex] while preserving register typing in
  [Hregister_types].

  Takes [Hregister_types] which holds [reg_typed_map directory_types] for the
  current state.
*)
Local Ltac step_directory Hregister_types :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq E.HSkip _) _ _ _ _ =>
      apply wp_hseq_step;
      apply wp_hskip_step;
      cbn [GoEffects.on_normal];
      cbv beta
  | |- GoEffectsExt.wp _ _ _ _ _ _ E.HSkip _ _ _ _ =>
      apply wp_hskip_step;
      cbn [GoEffects.on_normal];
      cbv beta
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HAssign ?target _) _ _ _ _ =>
      apply wp_hassign_step;
      unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
      cbn [StringOps4.heap_execute E.eval_expr StringOps4.H.eval_expr Nat.leb];
      norm_w;
      repeat match goal with
      | Hlu : H.lookup ?reg _ = Some _ |- context [H.lookup ?reg _] => rewrite Hlu
      end;
      norm_w;
      cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
      unfold StringOps4.write_register;
      match goal with
      | |- context [StringOps4.assign_local target ?rhs_value ?current_env] =>
          let Hassign := fresh "Hassign" in
          let Htyped := fresh "Htyped" in
          destruct (assign_reg_typed_ok directory_types current_env target _ rhs_value
                      directory_types_nodup Hregister_types
                      ltac:(repeat (try (left; reflexivity); right))
                      I
                      ltac:(first
                            [ apply SliceOps.value_of_typed
                            | cbn [Memory.typed];
                              try unfold Words.typed;
                              cbn [Words.kind_eqb Words.value_kind
                                   Words.value_integer andb];
                              norm_w; try assumption; reflexivity ]))
            as [_ [Hassign Htyped]];
          rewrite Hassign;
          clear Hregister_types;
          rename Htyped into Hregister_types;
          cbn [GoEffects.on_normal]
      end
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HAssign ?target _) _) _ _ _ _ =>
      in_seq ltac:(
        apply wp_hassign_step;
        unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
        cbn [StringOps4.heap_execute E.eval_expr StringOps4.H.eval_expr Nat.leb];
        norm_w;
        repeat match goal with
        | Hlu : H.lookup ?reg _ = Some _ |- context [H.lookup ?reg _] => rewrite Hlu
        end;
        norm_w;
        cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
        unfold StringOps4.write_register;
        match goal with
        | |- context [StringOps4.assign_local target ?rhs_value ?current_env] =>
            let Hassign := fresh "Hassign" in
            let Htyped := fresh "Htyped" in
            destruct (assign_reg_typed_ok directory_types current_env target _ rhs_value
                        directory_types_nodup Hregister_types
                        ltac:(repeat (try (left; reflexivity); right))
                        I
                        ltac:(first
                              [ apply SliceOps.value_of_typed
                              | cbn [Memory.typed];
                                try unfold Words.typed;
                                cbn [Words.kind_eqb Words.value_kind
                                     Words.value_integer andb];
                                norm_w; try assumption; reflexivity ]))
              as [_ [Hassign Htyped]];
            rewrite Hassign;
            clear Hregister_types;
            rename Htyped into Hregister_types;
            cbn [GoEffects.on_normal]
        end)
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HNumeric ?target _ _) _) _ _ _ _ =>
      in_seq ltac:(
        cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
        norm_w;
        repeat match goal with
        | Hlu : H.lookup ?reg _ = Some _ |- context [H.lookup ?reg _] => rewrite Hlu
        end;
        norm_w;
        unfold Numeric.eval, Numeric.lift_word, Numeric.integer, Numeric.converted,
               Operations.eval_binary, Operations.compare, Operations.compatible,
               Operations.shift, Operations.shift_integer, Operations.binary_integer,
               Words.of_Z, Words.kind_eqb, Words.value_kind, Words.value_integer;
        cbv beta iota;
        norm_w;
        cbn [Z.ltb Z.leb Z.eqb Z.compare Pos.compare Pos.compare_cont andb orb];
        norm_w;
        match goal with
        | |- context [H.assign_local target ?rhs_value ?current_env] =>
            let Hassign := fresh "Hassign" in
            let Htyped := fresh "Htyped" in
            destruct (assign_reg_typed_ok directory_types current_env target _ rhs_value
                        directory_types_nodup Hregister_types
                        ltac:(repeat (try (left; reflexivity); right))
                        I
                        ltac:(cbn [Memory.typed]; norm_w; try assumption; reflexivity))
              as [Hassign [_ Htyped]];
            rewrite Hassign;
            clear Hregister_types;
            rename Htyped into Hregister_types;
            cbn [GoEffects.on_normal]
        end)
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HCall [?target] "#slice.len" _) _) _ _ _ _ =>
      in_seq ltac:(
        cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr];
        norm_w;
        repeat match goal with
        | Hlu : H.lookup ?reg _ = Some _ |- context [H.lookup ?reg _] => rewrite Hlu
        end;
        norm_w;
        unfold GoEffectsExt.swp5;
        intro;
        cbn [SliceOps.eval GoEffectsExt.w_results Nat.leb StringOps4.assign_results];
        try (match goal with
             | Hlength : (SliceOps.len (SliceOps.hdr_raw ?slice_value) <=
                          SliceOps.cap (SliceOps.hdr_raw ?slice_value))%nat,
               Hcapacity : (SliceOps.off (SliceOps.hdr_raw ?slice_value) +
                            SliceOps.cap (SliceOps.hdr_raw ?slice_value) <=
                            List.length (SliceOps.contents ?current_heap
                                           (SliceOps.blk
                                              (SliceOps.hdr_raw ?slice_value))))%nat |-
               context [SliceOps.len
                          (SliceOps.hdr_raw
                             (SliceOps.value_of
                                (SliceOps.reslice
                                   (SliceOps.hdr_raw ?slice_value) ?start ?stop ?limit)))] =>
                 rewrite (len_hdr_raw_value_of_reslice
                            current_heap (SliceOps.hdr_raw slice_value)
                            start stop limit Hlength Hcapacity ltac:(lia))
             end);
        cbn [SliceOps.hdr_raw];
        unfold SliceOps.vint;
        match goal with
        | |- context [StringOps4.assign_local target ?rhs_value ?current_env] =>
            let Hassign := fresh "Hassign" in
            let Htyped := fresh "Htyped" in
            destruct (assign_reg_typed_ok directory_types current_env target
                        (Memory.Scalar Core.TInt) rhs_value
                        directory_types_nodup Hregister_types
                        ltac:(repeat (try (left; reflexivity); right))
                        I
                        ltac:(cbn [Memory.typed]; norm_w; reflexivity))
              as [_ [Hassign Htyped]];
            rewrite Hassign;
            clear Hregister_types;
            rename Htyped into Hregister_types;
            cbn [GoEffects.on_normal]
        end)
  end.

(**
  [directory_all] proves contract correctness, panic-freedom, and progress for
  [findSectionDescriptorIndex] in one verification pass.
*)
Local Lemma directory_all :
  EntryHeap.holds body directory_pre directory_post /\
  EntryHeap.never_panics body directory_pre /\
  EntryHeap.never_stuck body directory_pre.
Proof.
  apply (entry_all_of_vc body directory_pre directory_post rh_specs directory_invariants);
    [exact body_wf |].
  cbn [GoEffectsExt.program_vc_h GoEffects.program exported_program E.functions];
    split; [| exact I].
  unfold GoEffectsExt.fn_vc_h, EntryHeap.with_entry, directory_invariants;
    cbn [GoEffects.entry body Sem.mk_func exported_entry E.parameters
         E.function_results E.body E.result_slots String.eqb Ascii.eqb Bool.eqb];
    split; [reflexivity |].
  intros args values entry_env Hargs Hprepare heap Hprecondition.
  cbn [GoEffects.arg_values] in Hargs.
  destruct (H.lookup "buffer" args) as [buffer_value |] eqn:Hbuffer_lookup;
    cbn in Hargs; [| discriminate].
  destruct (H.lookup "headerSize" args) as [header_size_value |] eqn:Hheader_lookup;
    cbn in Hargs; [| discriminate].
  destruct (H.lookup "sectionCount" args) as [section_count_value |] eqn:Hcount_lookup;
    cbn in Hargs; [| discriminate].
  destruct (H.lookup "sectionID" args) as [section_id_value |] eqn:Hsection_id_lookup;
    cbn in Hargs; [| discriminate].
  injection Hargs as <-.
  open_prep_fn Hprepare Hvalues_match.
  apply andb_prop in Hvalues_match as [Hbuffer_typed Hvalues_match].
  apply andb_prop in Hvalues_match as [Hheader_typed Hvalues_match].
  apply andb_prop in Hvalues_match as [Hcount_typed Hvalues_match].
  apply andb_prop in Hvalues_match as [Hsection_id_typed _].
  destruct (EntryHeap.typed_word_inv _ _ Hheader_typed)
    as [header_size [-> Hheader_valid]],
           (EntryHeap.typed_word_inv _ _ Hcount_typed)
    as [section_count [-> Hcount_valid]],
           (EntryHeap.typed_word_inv _ _ Hsection_id_typed)
    as [section_id [-> Hsection_id_valid]].
  assert (Hheader_bounds : 0 <= header_size < 4294967296)
    by (apply (proj1 (Words.uint32_range _)), (proj1 (Words.validb_true_iff _ _));
        exact Hheader_valid).
  destruct Hprecondition
    as [_ [Hcount_bounds [Hsection_id_bounds [Hbuffer_reg [_ Hbuffer_bytes]]]]].
  unfold Sem.int, GoEffects.int in Hcount_bounds, Hsection_id_bounds.
  rewrite Hcount_lookup in Hcount_bounds.
  rewrite Hsection_id_lookup in Hsection_id_bounds.
  cbn in Hcount_bounds, Hsection_id_bounds.
  rh_entry_slice.
  open_seq;
    cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr
         H.lookup String.eqb Ascii.eqb Bool.eqb];
    unfold GoEffectsExt.swp5;
    intro growth1;
    destruct (own_byte_slice growth1 heap buffer_value Hslice_reg Hbuffer_bytes)
      as (buffer_owned & heap1 & -> & Hbuffer_ok & Hbuffer_elements & _);
    cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
         StringOps4.assign_local H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
    rewrite (same_shape_interface buffer_value buffer_owned Hbuffer_typed (proj1 Hbuffer_ok));
    cbn [orb GoEffects.on_normal];
    close_seq.
  repeat progress step_wp_basic.
  apply wp_hseq_step; apply wp_hfor_step; cbn [GoEffects.inv_lookup].
  match goal with
  | |- context [if ?cond then _ else _] =>
      replace cond with true by (vm_compute; reflexivity)
  end.
  split.
  - exists buffer_owned, header_size, section_count, section_id, 0, section_count;
      ssplit; try reflexivity; try exact Hbuffer_ok; try lia.
    + intros entry_buffer Hentry_buf.
      cbn [H.lookup String.eqb Ascii.eqb Bool.eqb] in Hentry_buf.
      injection Hentry_buf as <-.
      exact Hbuffer_elements.
    + intros register_name register_type Hin_types.
      repeat destruct Hin_types as [Hin_types | Hin_types]; try contradiction.
      all: injection Hin_types as <- <-;
           norm_w;
           cbn [H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
           try exact I;
           cbn [Memory.typed];
           unfold Words.typed;
           cbn [Words.kind_eqb Words.value_kind Words.value_integer andb];
           norm_w;
           reflexivity.
  - intros loop_env loop_heap
      (loop_buffer & loop_header & loop_count & loop_section_id & low & high &
       Hloop_buf & Hloop_header & Hloop_count & Hloop_section_id & Hlow & Hhigh &
       Hentry_header & Hentry_count & Hentry_section_id & Hloop_elements &
       Hloop_buf_ok & Hloop_header_bounds & Hloop_count_bounds &
       Hloop_id_bounds & Hlow_high & Hhigh_count & Hregister_types) _.
    cbn [H.lookup String.eqb Ascii.eqb Bool.eqb]
      in Hentry_header, Hentry_count, Hentry_section_id.
    injection Hentry_header as <-.
    injection Hentry_count as <-.
    injection Hentry_section_id as <-.
    destruct Hloop_buf_ok
      as (Hloop_buf_typed & Hloop_buf_length & Hloop_buf_cap_limit &
          Hloop_buf_capacity & Hloop_buf_bytes).
    unfold Core.int64_half in Hloop_buf_cap_limit.
    assert (Hloop_buf_view :
      SliceOps.elements loop_heap (SliceOps.hdr_raw loop_buffer) =
      SliceOps.hview heap buffer_value)
      by (apply Hloop_elements; reflexivity).
    cbn [E.eval_expr].
    step_directory Hregister_types.
    open_wp_if; norm_w.
    destruct (Z.ltb_spec low high) as [Hlow_lt_high | Hlow_ge_high];
      [| apply wp_hbreak_step;
         cbn [GoEffects.on_break GoEffects.on_normal];
         apply wp_hreturn_step;
         cbn [E.eval_values E.eval_expr GoEffects.ret_post GoEffects.arity
              GoEffects.spec_post H.values_match];
         split;
         [ vm_compute; reflexivity
         | unfold directory_post, Sem.result_bool_at, Sem.result_int_at,
                  GoEffects.result_bool_at, GoEffects.result_int_at;
           cbn;
           ssplit; intros; try reflexivity; discriminate ] ].
    pose proof (shiftr_1_mid low high ltac:(lia)) as (Hmiddle_bounds & _).
    set (middle := Z.shiftr (low + high) 1) in *.
    repeat progress step_directory Hregister_types.
    open_wp_if; norm_w.
    change (Z.shiftr (low + high) 1) with middle in Hregister_types |- *.
    revert Hregister_types.
    destruct (Z.ltb_spec
                (Z.of_nat (SliceOps.len (SliceOps.hdr_raw loop_buffer)))
                (header_size + middle * 16))
      as [Hoffset_clamped | Hoffset_in_bounds];
      intro Hregister_types;
      [ repeat progress step_directory Hregister_types
      | repeat progress step_directory Hregister_types ];
      (in_seq ltac:(
         cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr];
         norm_w;
         repeat match goal with
         | Hlu : H.lookup ?reg _ = Some _ |- context [H.lookup ?reg _] => rewrite Hlu
         end;
         norm_w;
         unfold GoEffectsExt.swp5;
         intro;
         cbn [SliceOps.eval];
         match goal with
         | |- context [((0 <=? ?start) && (?start <=? ?stop) && (?stop <=? ?limit))%bool] =>
             replace ((0 <=? start) && (start <=? stop) && (stop <=? limit))%bool
               with true by (symmetry; rewrite !andb_true_iff, !Z.leb_le; lia)
         end;
         cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results];
         match goal with
         | |- context [StringOps4.assign_local "#t16" ?slice_value ?current_env] =>
             destruct (assign_reg_typed_ok directory_types current_env "#t16"
                         Memory.Interface slice_value
                         directory_types_nodup Hregister_types
                         ltac:(repeat (try (left; reflexivity); right))
                         I ltac:(apply SliceOps.value_of_typed))
               as [_ [Hassign_entry_slice Htypes_after_entry_slice]];
             rewrite Hassign_entry_slice;
             clear Hregister_types;
             rename Htypes_after_entry_slice into Hregister_types;
             cbn [GoEffects.on_normal]
         end);
       repeat progress step_directory Hregister_types;
       open_wp_if; norm_w; cbn [Core.eval_bin option_map];
       match goal with
       | |- context [if (?entry_length <? 16) then _ else _] =>
           destruct (Z.ltb_spec entry_length 16) as [Hentry_short | Hentry_long]
       end;
       [ apply wp_hbreak_step;
         cbn [GoEffects.on_break GoEffects.on_normal];
         apply wp_hreturn_step;
         cbn [E.eval_values E.eval_expr GoEffects.ret_post GoEffects.arity
              GoEffects.spec_post H.values_match];
         split;
         [ vm_compute; reflexivity
         | unfold directory_post, Sem.result_bool_at, Sem.result_int_at,
                  GoEffects.result_bool_at, GoEffects.result_int_at;
           cbn;
           ssplit; intros; try reflexivity; discriminate ]
       | ]);
      [exfalso; lia |].
    repeat progress step_directory Hregister_types.
    destruct (SliceOps.blk (SliceOps.hdr_raw loop_buffer))
      as [buffer_block |] eqn:Hbuffer_block;
      [| cbn in Hloop_buf_capacity; lia].
    in_seq ltac:(
      cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr];
      norm_w;
      unfold GoEffectsExt.swp5;
      intro;
      cbn [SliceOps.eval];
      rewrite (hdr_raw_value_of_reslice_some _ _ _ _ _ Hbuffer_block);
      cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap];
      match goal with
      | |- context [((0 <=? 2) && (2 <=? ?stop) && (?stop <=? ?limit))%bool] =>
          replace ((0 <=? 2) && (2 <=? stop) && (stop <=? limit))%bool with true
            by (symmetry; rewrite !andb_true_iff, !Z.leb_le; lia)
      end;
      cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results];
      match goal with
      | |- context [StringOps4.assign_local "#t19" ?slice_value ?current_env] =>
          destruct (assign_reg_typed_ok directory_types current_env "#t19"
                      Memory.Interface slice_value
                      directory_types_nodup Hregister_types
                      ltac:(repeat (try (left; reflexivity); right))
                      I ltac:(apply SliceOps.value_of_typed))
            as [_ [Hassign_low_byte Htypes_after_low_byte]];
          rewrite Hassign_low_byte;
          clear Hregister_types;
          rename Htypes_after_low_byte into Hregister_types;
          cbn [GoEffects.on_normal]
      end).
    open_seq;
      cbn [GoEffectsExt.wp SliceOps.slice_call E.eval_values E.eval_expr];
      norm_w;
      unfold GoEffectsExt.swp5;
      intro;
      cbn [SliceOps.eval];
      erewrite hdr_raw_value_of_reslice_some; [| reflexivity];
      cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap SliceOps.endian_size];
      norm_w;
      match goal with
      | |- context [Nat.leb 2 ?slice_length] =>
          replace (Nat.leb 2 slice_length) with true
            by (symmetry; apply Nat.leb_le; lia)
      end;
      unfold SliceOps.decode_endian;
      cbn [SliceOps.endian_word_kind SliceOps.endian_size
           GoEffectsExt.w_results Nat.leb StringOps4.assign_results];
      match goal with
      | |- context [SliceOps.take_bytes 2 ?slice_elements] =>
          rewrite (take_bytes_2_nth slice_elements)
            by (unfold SliceOps.elements, SliceOps.segment;
                cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap];
                rewrite length_firstn, length_skipn; lia);
          set (low_byte := nth 0 slice_elements 0);
          set (high_byte := nth 1 slice_elements 0);
          assert (Hlow_byte_eq :
            low_byte = nth (Z.to_nat (header_size + middle * 16 + 2))
                        (SliceOps.hview heap buffer_value) 0)
            by (unfold low_byte; rewrite <- Hloop_buf_view;
                unfold SliceOps.elements, SliceOps.segment;
                cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap];
                rewrite Hbuffer_block, !nth_firstn_lt, !nth_skipn by lia;
                f_equal; lia);
          assert (Hhigh_byte_eq :
            high_byte = nth (Z.to_nat (header_size + middle * 16 + 2 + 1))
                         (SliceOps.hview heap buffer_value) 0)
            by (unfold high_byte; rewrite <- Hloop_buf_view;
                unfold SliceOps.elements, SliceOps.segment;
                cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap];
                rewrite Hbuffer_block, !nth_firstn_lt, !nth_skipn by lia;
                f_equal; lia);
          assert (Hlow_byte_bounds : 0 <= low_byte < 256)
            by (unfold low_byte, SliceOps.elements, SliceOps.segment;
                cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap];
                rewrite nth_firstn_lt, nth_skipn by lia;
                apply SliceOps.elems_in_nth; [lia | exact Hloop_buf_bytes]);
          assert (Hhigh_byte_bounds : 0 <= high_byte < 256)
            by (unfold high_byte, SliceOps.elements, SliceOps.segment;
                cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap];
                rewrite nth_firstn_lt, nth_skipn by lia;
                apply SliceOps.elems_in_nth; [lia | exact Hloop_buf_bytes]);
          destruct (decode_le16_bytes low_byte high_byte Hlow_byte_bounds Hhigh_byte_bounds)
            as (Hdecode & Hdecode_bounds & Hlow_mask & Hhigh_shift);
          rewrite Hdecode
      end;
      unfold Words.of_Z;
      norm_w;
      match goal with
      | |- context [StringOps4.assign_local "#t20" ?decoded_value ?current_env] =>
          destruct (assign_reg_typed_ok directory_types current_env "#t20"
                      (Memory.Word Words.Uint32) decoded_value
                      directory_types_nodup Hregister_types
                      ltac:(repeat (try (left; reflexivity); right))
                      I
                      ltac:(cbn [Memory.typed]; unfold Words.typed;
                            cbn [Words.kind_eqb Words.value_kind
                                 Words.value_integer andb];
                            norm_w; reflexivity))
            as [_ [Hassign_high_byte Htypes_after_high_byte]];
          rewrite Hassign_high_byte;
          clear Hregister_types;
          rename Htypes_after_high_byte into Hregister_types;
          cbn [GoEffects.on_normal]
      end;
      close_seq.
    repeat progress step_directory Hregister_types.
    open_wp_if; norm_w.
    destruct (Z.ltb_spec (low_byte + high_byte * 256) section_id)
      as [Hentry_lt_target | Hentry_ge_target];
      [ repeat progress step_directory Hregister_types;
        try (apply wp_hskip_step; cbn [GoEffects.on_normal]);
        exists loop_buffer, header_size, section_count, section_id, (middle + 1), high;
        ssplit; norm_w;
          try assumption; try reflexivity; try lia;
        unfold byte_slice_ok; rewrite Hbuffer_block;
        exact (conj Hloop_buf_typed
                 (conj Hloop_buf_length
                    (conj Hloop_buf_cap_limit
                       (conj Hloop_buf_capacity Hloop_buf_bytes))))
      |].
    repeat progress step_directory Hregister_types.
    open_wp_if; norm_w.
    destruct (Z.ltb_spec section_id (low_byte + high_byte * 256))
      as [Hentry_gt_target | Hentry_eq_target];
      [ repeat progress step_directory Hregister_types;
        try (apply wp_hskip_step; cbn [GoEffects.on_normal]);
        exists loop_buffer, header_size, section_count, section_id, low, middle;
        ssplit; norm_w;
          try assumption; try reflexivity; try lia;
        unfold byte_slice_ok; rewrite Hbuffer_block;
        exact (conj Hloop_buf_typed
                 (conj Hloop_buf_length
                    (conj Hloop_buf_cap_limit
                       (conj Hloop_buf_capacity Hloop_buf_bytes))))
      |].
    assert (Hmatched_id : low_byte + high_byte * 256 = section_id) by lia.
    apply wp_hreturn_step;
      cbn [E.eval_values E.eval_expr GoEffects.ret_post
           GoEffects.arity GoEffects.spec_post];
      unfold H.values_match; cbn [andb]; norm_w;
      split;
      [ cbn [Memory.typed]; unfold Words.typed;
        cbn [Words.kind_eqb Words.value_kind Words.value_integer andb];
        norm_w; reflexivity
      |].
    unfold directory_post, Sem.int, GoEffects.int,
           Sem.result_int_at, Sem.result_bool_at,
           GoEffects.result_int_at, GoEffects.result_bool_at,
           Sem.hseq, GoSlices.hseq.
    rewrite Hbuffer_lookup, Hheader_lookup, Hcount_lookup, Hsection_id_lookup.
    cbn [nth_error GoEffects.int_of GoEffects.bool_of Words.value_integer].
    assert (Hbuffer_length_eq :
      RSE.length (GoSlices.hseq_of heap (Some buffer_value)) =
      Z.of_nat (SliceOps.len (SliceOps.hdr_raw loop_buffer)))
      by (destruct Hslice_reg
            as [(block & offset & slice_length & slice_capacity & Hheader & _ & _ & _ & _)
               | [Hheader Hnil]];
          [ rewrite (rh_hseq_length_hdr heap buffer_value block offset
                       slice_length slice_capacity Hheader);
            assert (Hview_len :
              List.length (SliceOps.elements loop_heap (SliceOps.hdr_raw loop_buffer)) =
              List.length (SliceOps.hview heap buffer_value))
              by (rewrite Hloop_buf_view; reflexivity);
            unfold SliceOps.elements, SliceOps.segment, SliceOps.hview in Hview_len;
            rewrite Hbuffer_block, Hheader, SliceOps.length_window,
                    length_firstn, length_skipn in Hview_len;
            lia
          | subst buffer_value;
            rewrite rh_hseq_length_nil;
            assert (Hview_len :
              List.length (SliceOps.elements loop_heap (SliceOps.hdr_raw loop_buffer)) = 0%nat)
              by (rewrite Hloop_buf_view; reflexivity);
            unfold SliceOps.elements, SliceOps.segment in Hview_len;
            rewrite Hbuffer_block, length_firstn, length_skipn in Hview_len;
            lia ]).
    assert (Hbuffer_index_eq :
      forall byte_index,
        0 <= byte_index < Z.of_nat (SliceOps.len (SliceOps.hdr_raw loop_buffer)) ->
        RSE.index (GoSlices.hseq_of heap (Some buffer_value)) byte_index =
        nth (Z.to_nat byte_index) (SliceOps.hview heap buffer_value) 0)
      by (intros byte_index Hbyte_bounds;
          destruct Hslice_reg
            as [(block & offset & slice_length & slice_capacity & Hheader & _ & _ & _ & _)
               | [Hheader Hnil]];
          [ rewrite (rh_hseq_index_hdr
                       heap buffer_value block offset
                       slice_length slice_capacity byte_index Hheader)
              by (rewrite (rh_hseq_length_hdr
                             heap buffer_value block offset
                             slice_length slice_capacity Hheader)
                    in Hbuffer_length_eq; lia);
            unfold SliceOps.hview;
            rewrite Hheader, SliceOps.nth_window_lt
              by (rewrite (rh_hseq_length_hdr
                             heap buffer_value block offset
                             slice_length slice_capacity Hheader)
                    in Hbuffer_length_eq; lia);
            reflexivity
          | subst buffer_value;
            rewrite rh_hseq_length_nil in Hbuffer_length_eq;
            lia ]).
    ssplit.
    + intro Hnot_found; exfalso; exact (Hnot_found eq_refl).
    + intros _.
      rewrite !RSE.wrap_u_id
        by (unfold RSE.in_unsigned, RSE.modulus;
            cbn [Z.pow Z.pow_pos Pos.iter]; lia).
      lia.
    + intros _.
      rewrite Hbuffer_length_eq, !RSE.wrap_u_id
        by (unfold RSE.in_unsigned, RSE.modulus;
            cbn [Z.pow Z.pow_pos Pos.iter]; lia).
      lia.
    + intros _.
      rewrite (RSE.wrap_u_id 64 header_size), (RSE.wrap_u_id 64 middle)
        by (unfold RSE.in_unsigned, RSE.modulus;
            cbn [Z.pow Z.pow_pos Pos.iter]; lia).
      split; [rewrite Hbuffer_length_eq; lia |].
      rewrite Hbuffer_index_eq by lia.
      rewrite <- Hlow_byte_eq, (RSE.wrap_u_id 16 low_byte), <- Hmatched_id, Hlow_mask
        by (unfold RSE.in_unsigned, RSE.modulus;
            cbn [Z.pow Z.pow_pos Pos.iter]; lia).
      reflexivity.
    + intros _.
      rewrite (RSE.wrap_u_id 64 header_size), (RSE.wrap_u_id 64 middle)
        by (unfold RSE.in_unsigned, RSE.modulus;
            cbn [Z.pow Z.pow_pos Pos.iter]; lia).
      split; [rewrite Hbuffer_length_eq; lia |].
      rewrite Hbuffer_index_eq by lia.
      rewrite <- Hhigh_byte_eq, (RSE.wrap_u_id 16 high_byte), <- Hmatched_id, Hhigh_shift
        by (unfold RSE.in_unsigned, RSE.modulus;
            cbn [Z.pow Z.pow_pos Pos.iter]; lia).
      reflexivity.
Qed.

(**
  [findSectionDescriptorIndex_contract] proves the exported contract,
  panic-freedom, and termination obligations for [findSectionDescriptorIndex].
*)
Theorem findSectionDescriptorIndex_contract : subject_goal.
Proof.
  unfold subject_goal; ssplit.
  - intros args initial_heap result exit_heap Hprecondition Hrun.
    exact (proj1 (proj1 directory_all args initial_heap result exit_heap Hprecondition Hrun)).
  - intros args initial_heap result exit_heap Hprecondition Hrun.
    exact (proj1 (proj2 (proj1 directory_all
      args initial_heap result exit_heap Hprecondition Hrun))).
  - intros args initial_heap result exit_heap Hprecondition Hrun.
    exact (proj1 (proj2 (proj2 (proj1 directory_all
      args initial_heap result exit_heap Hprecondition Hrun)))).
  - intros args initial_heap result exit_heap Hprecondition Hrun.
    exact (proj1 (proj2 (proj2 (proj2 (proj1 directory_all
      args initial_heap result exit_heap Hprecondition Hrun))))).
  - intros args initial_heap result exit_heap Hprecondition Hrun.
    exact (proj2 (proj2 (proj2 (proj2 (proj1 directory_all
      args initial_heap result exit_heap Hprecondition Hrun))))).
  - exact (proj1 (proj2 directory_all)).
  - unfold goal_6.
    apply (GoEffectsTotal.terminates_from_heap_of_tvc
             body _ (fun _ => GoEffects.no_spec)
             directory_term_invariants directory_measures directory_ranks).
    cbn [GoEffectsTotal.tprogram_vc GoEffects.program exported_program E.functions];
      split; [| exact I].
    unfold GoEffectsTotal.tfn_vc, EntryHeap.with_entry,
           directory_term_invariants, directory_measures, directory_ranks;
      cbn [GoEffects.entry body Sem.mk_func exported_entry E.parameters
           E.function_results E.body E.result_slots String.eqb Ascii.eqb Bool.eqb
           GoEffectsTotal.rank_level GoEffectsTotal.rank_measure];
      split; [reflexivity |].
    intros args values entry_env Hargs Hprepare heap Hprecondition.
    cbn [GoEffects.arg_values] in Hargs.
    destruct (H.lookup "buffer" args) as [buffer_value |] eqn:Hbuffer_lookup;
      cbn in Hargs; [| discriminate].
    destruct (H.lookup "headerSize" args) as [header_size_value |] eqn:Hheader_lookup;
      cbn in Hargs; [| discriminate].
    destruct (H.lookup "sectionCount" args) as [section_count_value |] eqn:Hcount_lookup;
      cbn in Hargs; [| discriminate].
    destruct (H.lookup "sectionID" args) as [section_id_value |] eqn:Hsection_id_lookup;
      cbn in Hargs; [| discriminate].
    injection Hargs as <-.
    open_prep_fn Hprepare Hvalues_match.
    apply andb_prop in Hvalues_match as [_ Hvalues_match].
    apply andb_prop in Hvalues_match as [_ Hvalues_match].
    apply andb_prop in Hvalues_match as [Hcount_typed _].
    destruct (EntryHeap.typed_word_inv _ _ Hcount_typed) as [section_count [-> _]].
    destruct Hprecondition as [_ [Hcount_bounds _]].
    unfold Sem.int, GoEffects.int in Hcount_bounds.
    rewrite Hcount_lookup in Hcount_bounds.
    cbn in Hcount_bounds.
    open_tseq;
      cbn [GoEffectsTotal.twp SliceOps.slice_call E.eval_values E.eval_expr
           H.lookup String.eqb Ascii.eqb Bool.eqb];
      unfold GoEffectsExt.swp5;
      intro;
      destruct (SliceOps.eval _ SliceOps.Own _ _) as [owned_values owned_heap | |];
      try exact I;
      unfold GoEffectsExt.w_results, GoEffectsTotal.top_level;
      cbn [Nat.leb StringOps4.assign_results];
      destruct owned_values as [| owned_value [| ? ?]]; try exact I;
      match goal with
      | |- match match ?step with _ => _ end with _ => _ end =>
          destruct step as [env1 |] eqn:Henv_after_zero; [| exact I]
      end;
      cbn [GoEffects.on_normal];
      close_tseq.
    assert (Hcount_after_zero :
      H.lookup "sectionCount" env1 =
      Some (Memory.WordValue (Words.Word Words.Uint32 section_count)))
      by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_zero); reflexivity).
    open_tseq;
      cbn [GoEffectsTotal.twp];
      unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
      cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
           E.eval_expr StringOps4.H.eval_expr];
      unfold StringOps4.write_register;
      match goal with
      | |- context [StringOps4.assign_local ?register_name ?register_value ?current_env] =>
          destruct (StringOps4.assign_local register_name register_value current_env)
            as [env2 |] eqn:Henv_after_low;
          [| exact I]
      end;
      cbn [GoEffects.on_normal];
      close_tseq.
    assert (Hlow_after_init :
      H.lookup "low" env2 = Some (Memory.WordValue (Words.Word Words.Uint32 0)))
      by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_low); reflexivity).
    assert (Hcount_after_low :
      H.lookup "sectionCount" env2 =
      Some (Memory.WordValue (Words.Word Words.Uint32 section_count)))
      by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_low); exact Hcount_after_zero).
    open_tseq;
      cbn [GoEffectsTotal.twp E.eval_values E.eval_expr];
      rewrite Hcount_after_low;
      unfold Numeric.eval, Numeric.integer, Numeric.converted,
             Words.of_Z, Words.value_kind, Words.value_integer;
      cbv beta iota;
      norm_w;
      match goal with
      | |- match ?step with _ => _ end =>
          destruct step as [env3 |] eqn:Henv_after_high; [| exact I]
      end;
      cbn [GoEffects.on_normal];
      close_tseq.
    assert (Hlow_after_high :
      H.lookup "low" env3 = Some (Memory.WordValue (Words.Word Words.Uint32 0)))
      by (rewrite (assign4_lookup _ _ _ _ _
                     (StringOps4.assign_local_extends _ _ _ _ Henv_after_high));
          exact Hlow_after_init).
    assert (Htemp_zero_after_high :
      H.lookup "#t0" env3 = Some (Memory.WordValue (Words.Word Words.Uint32 section_count)))
      by (rewrite (assign4_lookup _ _ _ _ _
                     (StringOps4.assign_local_extends _ _ _ _ Henv_after_high));
          reflexivity).
    open_tseq;
      cbn [GoEffectsTotal.twp];
      unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
      cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
           E.eval_expr StringOps4.H.eval_expr];
      rewrite Htemp_zero_after_high;
      cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
      unfold StringOps4.write_register;
      match goal with
      | |- context [StringOps4.assign_local ?register_name ?register_value ?current_env] =>
          destruct (StringOps4.assign_local register_name register_value current_env)
            as [env4 |] eqn:Henv_after_prep;
          [| exact I]
      end;
      cbn [GoEffects.on_normal];
      close_tseq.
    assert (Hlow_entry_ready :
      H.lookup "low" env4 = Some (Memory.WordValue (Words.Word Words.Uint32 0)))
      by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_prep); exact Hlow_after_high).
    assert (Hhigh_entry_ready :
      H.lookup "high" env4 = Some (Memory.WordValue (Words.Word Words.Uint32 section_count)))
      by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_prep); reflexivity).
    repeat lazymatch goal with
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
        apply twp_hseq_assoc
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HFor _ _ _) _) _ _ _ _ =>
        fail
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq ?stmt1 _) _ _ _ _ =>
        apply twp_hseq_step;
        eapply (twp_no_touch (GoEffects.program body) _ _ _ _ _ _
                  ["low"; "high"] stmt1 _ _ _ ltac:(vm_compute; reflexivity));
        [ intros ? ? Hkeep;
          cbn [GoEffects.on_normal];
          cbv beta;
          rewrite <- (Hkeep "low" (or_introl eq_refl)) in Hlow_entry_ready;
          rewrite <- (Hkeep "high" (or_intror (or_introl eq_refl))) in Hhigh_entry_ready;
          clear Hkeep
        | intros; exact I ]
    end.
    apply twp_hseq_step; apply twp_hfor_step;
      cbn [GoEffects.inv_lookup GoEffectsTotal.meas_lookup].
    repeat match goal with
    | |- context [if ?cond then _ else _] =>
        replace cond with true by (vm_compute; reflexivity)
    end.
    split;
      [ exists 0, section_count;
        ssplit; try assumption; lia
      | ].
    intros loop_env loop_heap (low & high & Hlow & Hhigh & Hlow_high & Hhigh_bound) _.
    cbn [E.eval_expr].
    split;
      [ unfold Sem.local_int, GoEffects.local_int, GoEffects.int;
        rewrite Hlow, Hhigh; cbn; lia
      |].
    open_tseq;
      cbn [GoEffectsTotal.twp E.eval_values E.eval_expr];
      rewrite Hlow, Hhigh;
      unfold Numeric.eval, Operations.compare, Operations.compatible,
             Words.kind_eqb, Words.value_kind, Words.value_integer;
      cbv beta iota;
      norm_w;
      match goal with
      | |- match ?step with _ => _ end =>
          destruct step as [env5 |] eqn:Henv_after_sum; [| exact I]
      end;
      cbn [GoEffects.on_normal];
      close_tseq.
    apply twp_hif_step; cbn [E.eval_expr];
      rewrite (assign4_lookup _ _ _ _ _
                 (StringOps4.assign_local_extends _ _ _ _ Henv_after_sum));
      cbn [String.eqb Ascii.eqb Bool.eqb];
      destruct (Z.ltb_spec low high) as [Hlow_lt_high | Hlow_ge_high];
      cbv iota;
      [| apply twp_hbreak_step;
         cbn [GoEffects.on_break GoEffects.on_normal];
         apply twp_hreturn_step;
         destruct (E.eval_values _ _ _); exact I ].
    assert (Hlow_after_sum :
      H.lookup "low" env5 = Some (Memory.WordValue (Words.Word Words.Uint32 low)))
      by (rewrite (assign4_lookup _ _ _ _ _
                     (StringOps4.assign_local_extends _ _ _ _ Henv_after_sum));
          exact Hlow).
    assert (Hhigh_after_sum :
      H.lookup "high" env5 = Some (Memory.WordValue (Words.Word Words.Uint32 high)))
      by (rewrite (assign4_lookup _ _ _ _ _
                     (StringOps4.assign_local_extends _ _ _ _ Henv_after_sum));
          exact Hhigh).
    pose proof (shiftr_1_mid low high ltac:(lia)) as (Hmiddle_bounds & Hdec_low & Hdec_high).
    set (middle := Z.shiftr (low + high) 1) in *.
    open_tseq;
      cbn [GoEffectsTotal.twp E.eval_values E.eval_expr];
      rewrite Hlow_after_sum, Hhigh_after_sum;
      unfold Numeric.eval, Numeric.lift_word, Operations.eval_binary,
             Operations.compatible, Operations.binary_integer,
             Words.of_Z, Words.kind_eqb, Words.value_kind, Words.value_integer;
      cbv beta iota;
      norm_w;
      match goal with
      | |- match ?step with _ => _ end =>
          destruct step as [env6 |] eqn:Henv_after_shift; [| exact I]
      end;
      cbn [GoEffects.on_normal];
      close_tseq.
    open_tseq;
      cbn [GoEffectsTotal.twp E.eval_values E.eval_expr];
      rewrite (assign4_lookup _ _ _ _ _
                 (StringOps4.assign_local_extends _ _ _ _ Henv_after_shift));
      cbn [String.eqb Ascii.eqb Bool.eqb];
      unfold Numeric.eval, Numeric.lift_word, Numeric.integer,
             Operations.shift, Operations.shift_integer,
             Words.of_Z, Words.value_kind, Words.value_integer;
      cbv beta iota;
      norm_w;
      change (1 <? 0) with false;
      change (1 <? 64) with true;
      cbv beta iota;
      norm_w;
      match goal with
      | |- match ?step with _ => _ end =>
          destruct step as [env7 |] eqn:Henv_after_middle; [| exact I]
      end;
      cbn [GoEffects.on_normal];
      close_tseq.
    open_tseq;
      cbn [GoEffectsTotal.twp];
      unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
      cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
           E.eval_expr StringOps4.H.eval_expr];
      rewrite (assign4_lookup _ _ _ _ _
                 (StringOps4.assign_local_extends _ _ _ _ Henv_after_middle));
      cbn [String.eqb Ascii.eqb Bool.eqb StringOps4.heap_execute StringOps4.H.eval_expr];
      unfold StringOps4.write_register;
      match goal with
      | |- context [StringOps4.assign_local ?register_name ?register_value ?current_env] =>
          destruct (StringOps4.assign_local register_name register_value current_env)
            as [env8 |] eqn:Henv_after_entry_check;
          [| exact I]
      end;
      cbn [GoEffects.on_normal];
      close_tseq.
    assert (Hlow_before_branch :
      H.lookup "low" env8 = Some (Memory.WordValue (Words.Word Words.Uint32 low)))
      by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_entry_check),
                  (assign4_lookup _ _ _ _ _
                     (StringOps4.assign_local_extends _ _ _ _ Henv_after_middle)),
                  (assign4_lookup _ _ _ _ _
                     (StringOps4.assign_local_extends _ _ _ _ Henv_after_shift));
          exact Hlow_after_sum).
    assert (Hhigh_before_branch :
      H.lookup "high" env8 = Some (Memory.WordValue (Words.Word Words.Uint32 high)))
      by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_entry_check),
                  (assign4_lookup _ _ _ _ _
                     (StringOps4.assign_local_extends _ _ _ _ Henv_after_middle)),
                  (assign4_lookup _ _ _ _ _
                     (StringOps4.assign_local_extends _ _ _ _ Henv_after_shift));
          exact Hhigh_after_sum).
    assert (Hmiddle_before_branch :
      H.lookup "middle" env8 = Some (Memory.WordValue (Words.Word Words.Uint32 middle)))
      by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_entry_check); reflexivity).
    repeat lazymatch goal with
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
        apply twp_hseq_assoc
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HIf (E.ERegister "#t21") _ _) _ _ _ _ =>
        fail
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq ?stmt1 _) _ _ _ _ =>
        apply twp_hseq_step;
        eapply (twp_no_touch (GoEffects.program body) _ _ _ _ _ _
                  ["low"; "high"; "middle"] stmt1 _ _ _
                  ltac:(vm_compute; reflexivity));
        [ intros ? ? Hkeep;
          cbn [GoEffects.on_normal];
          cbv beta;
          rewrite <- (Hkeep "low" (or_introl eq_refl)) in Hlow_before_branch;
          rewrite <- (Hkeep "high" (or_intror (or_introl eq_refl))) in Hhigh_before_branch;
          rewrite <- (Hkeep "middle" (or_intror (or_intror (or_introl eq_refl))))
            in Hmiddle_before_branch;
          clear Hkeep
        | intros; exact I ]
    end.
    apply twp_if_both.
    + open_tseq;
        cbn [GoEffectsTotal.twp E.eval_values E.eval_expr];
        rewrite Hmiddle_before_branch;
        unfold Numeric.eval, Numeric.lift_word, Operations.eval_binary,
               Operations.compatible, Operations.binary_integer,
               Words.of_Z, Words.kind_eqb, Words.value_kind, Words.value_integer;
        cbv beta iota;
        norm_w;
        match goal with
        | |- match ?step with _ => _ end =>
            destruct step as [env9 |] eqn:Henv_after_low_update; [| exact I]
        end;
        cbn [GoEffects.on_normal];
        close_tseq.
      apply twp_hassign_step;
        unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
        cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
             E.eval_expr StringOps4.H.eval_expr];
        rewrite (assign4_lookup _ _ _ _ _
                   (StringOps4.assign_local_extends _ _ _ _ Henv_after_low_update));
        cbn [String.eqb Ascii.eqb Bool.eqb StringOps4.heap_execute StringOps4.H.eval_expr];
        unfold StringOps4.write_register;
        match goal with
        | |- context [StringOps4.assign_local ?register_name ?register_value ?current_env] =>
            destruct (StringOps4.assign_local register_name register_value current_env)
              as [env10 |] eqn:Henv_after_high_update;
            [| exact I]
        end;
        cbn [GoEffects.on_normal];
        apply twp_hskip_step;
        cbn [GoEffects.on_normal].
      assert (Hlow_after_branch :
        H.lookup "low" env10 =
        Some (Memory.WordValue (Words.Word Words.Uint32 (middle + 1))))
        by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_high_update); reflexivity).
      assert (Hhigh_after_branch :
        H.lookup "high" env10 = Some (Memory.WordValue (Words.Word Words.Uint32 high)))
        by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_high_update),
                    (assign4_lookup _ _ _ _ _
                       (StringOps4.assign_local_extends _ _ _ _ Henv_after_low_update));
            exact Hhigh_before_branch).
      split;
        [ exists (middle + 1), high; ssplit; try assumption; lia
        | unfold Sem.local_int, GoEffects.local_int, GoEffects.int;
          rewrite Hlow, Hhigh, Hlow_after_branch, Hhigh_after_branch;
          cbn [GoEffects.int_of Words.value_integer]; lia ].
    + apply twp_hseq_step;
        eapply (twp_no_touch (GoEffects.program body) _ _ _ _ _ _
                  ["low"; "high"; "middle"]);
        [vm_compute; reflexivity | | intros; exact I].
      intros env9 heap9 Hkeep; cbn [GoEffects.on_normal]; cbv beta.
      rewrite <- (Hkeep "low" (or_introl eq_refl)) in Hlow_before_branch.
      rewrite <- (Hkeep "middle" (or_intror (or_intror (or_introl eq_refl))))
        in Hmiddle_before_branch.
      apply twp_if_both;
        [| apply twp_hreturn_step; destruct (E.eval_values _ _ _); exact I].
      apply twp_hassign_step;
        unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
        cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
             E.eval_expr StringOps4.H.eval_expr];
        rewrite Hmiddle_before_branch;
        cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
        unfold StringOps4.write_register;
        match goal with
        | |- context [StringOps4.assign_local ?register_name ?register_value ?current_env] =>
            destruct (StringOps4.assign_local register_name register_value current_env)
              as [env10 |] eqn:Henv_after_high_update;
            [| exact I]
        end;
        cbn [GoEffects.on_normal];
        apply twp_hskip_step;
        cbn [GoEffects.on_normal].
      assert (Hlow_after_branch :
        H.lookup "low" env10 = Some (Memory.WordValue (Words.Word Words.Uint32 low)))
        by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_high_update);
            exact Hlow_before_branch).
      assert (Hhigh_after_branch :
        H.lookup "high" env10 = Some (Memory.WordValue (Words.Word Words.Uint32 middle)))
        by (rewrite (assign4_lookup _ _ _ _ _ Henv_after_high_update); reflexivity).
      split;
        [ exists low, middle; ssplit; try assumption; lia
        | unfold Sem.local_int, GoEffects.local_int, GoEffects.int;
          rewrite Hlow, Hhigh, Hlow_after_branch, Hhigh_after_branch;
          cbn [GoEffects.int_of Words.value_integer]; lia ].
    + exact I.
Qed.

(**
  [findSectionDescriptorIndex_contract_nostuck] proves that
  [findSectionDescriptorIndex] never gets stuck from any valid entry state.
*)
Theorem findSectionDescriptorIndex_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 directory_all)).
Qed.
