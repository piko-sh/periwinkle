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
From RocqHopper.Profiles.Go Require Import GoEffectsTotal.
From Proofs.proofs.lib Require Import EntryHeapAll WireStep GraphVerify.
From RH.Subjects.proofs.wire.checkTreeOwnedCompleteness Require Import
  checkTreeOwnedCompleteness_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [zero_dag_node_spec] is the zero value of [DAGNodeSpec] used to type-tag the
  [intermediates] value slice.
*)
Local Definition zero_dag_node_spec : Memory.mem_value :=
  Memory.zero
    (Memory.Struct
       [("Slot", Memory.Word Words.Uint32);
        ("EdgeStart", Memory.Word Words.Uint32);
        ("EdgeCount", Memory.Word Words.Uint32)]).

(**
  [zero_section_meta] is the zero value of [SectionMeta] used to type-tag the [sections]
  value slice.
*)
Local Definition zero_section_meta : Memory.mem_value :=
  Memory.zero
    (Memory.Struct
       [("Offset", Memory.Word Words.Uint32);
        ("ByteLength", Memory.Word Words.Uint32);
        ("Count", Memory.Word Words.Uint32);
        ("Stride", Memory.Word Words.Uint32);
        ("Present", Memory.Scalar Core.TBool);
        ("Flags", Memory.Scalar Core.TInt)]).

(**
  [check_tree_pre] captures the value-slice registrations required by
  [checkTreeOwnedCompleteness].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the three input value slices.
*)
Local Definition check_tree_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  Sem.vslice_reg heap args "intermediates" /\
  EntryHeap.value_slice heap args "intermediates" zero_dag_node_spec /\
  Sem.vslice_reg heap args "sections" /\
  EntryHeap.value_slice heap args "sections" zero_section_meta /\
  Sem.vslice_reg heap args "cursors" /\
  EntryHeap.value_slice heap args "cursors" (Memory.zero (Memory.Word Words.Uint64)).

(**
  [check_tree_post] states that [checkTreeOwnedCompleteness] returns [true] whenever
  [strict] is false and reports an in-bounds [intermediates] index whenever it returns
  [false].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the [(int, bool)] pair.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition check_tree_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  (~ Sem.bool args "strict" = true -> Sem.result_bool_at 1 results = true) /\
  (~ Sem.result_bool_at 1 results = true ->
   (Sem.result_int_at 0 results >= 0)%Z /\
   (Sem.result_int_at 0 results < RSE.length (Sem.vseq args "intermediates"))%Z).

(**
  [vslice_own_view] evaluates [#vslice.own] uniformly for any registered value slice
  (non-nil or nil), preserving the heap and slice length.

  Takes [entryHeap] ([Memory.heap]) which is the entry memory heap.
  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [name] ([string]) which identifies the slice parameter.
  Takes [rawVal] ([Memory.mem_value]) which is the argument value.
*)
Local Lemma vslice_own_view
    (entryHeap : Memory.heap)
    (args : E.env)
    (name : string)
    (rawVal : Memory.mem_value) :
  H.lookup name args = Some rawVal ->
  GoSlices.vslice_reg entryHeap args name ->
  exists ownedVal : Memory.mem_value,
    (forall growth heap,
       SliceOps.eval growth (SliceOps.Vals SliceOps.VOwn) [rawVal] heap =
       SliceOps.Values [ownedVal] heap) /\
    Memory.typed Memory.Interface ownedVal = true /\
    Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownedVal)) =
      RSE.length (Sem.vseq args name) /\
    Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownedVal)) < Core.int64_half.
Proof.
  intros Hlu Hreg.
  destruct (vslice_reg_inv entryHeap args name rawVal Hlu Hreg)
    as [(backing & offset & sliceLen & capacity & Hhdr & _ & Hle & Hlt) |
        (Hhdr & ->)].
  - exists (SliceOps.value_of (SliceOps.Hdr (Some backing) offset sliceLen capacity)).
    split; [| split; [| split]].
    + intros growth heap.
      cbn [SliceOps.eval SliceOps.veval].
      rewrite Hhdr.
      reflexivity.
    + apply SliceOps.value_of_typed.
    + unfold Sem.vseq, GoSlices.vseq.
      rewrite Hlu.
      rewrite (vseq_length_hdr rawVal backing offset sliceLen capacity Hhdr).
      change (SliceOps.hdr_raw
                (SliceOps.value_of (SliceOps.Hdr (Some backing) offset sliceLen capacity)))
        with (SliceOps.Hdr (Some backing) offset sliceLen capacity).
      reflexivity.
    + change (SliceOps.hdr_raw
                (SliceOps.value_of (SliceOps.Hdr (Some backing) offset sliceLen capacity)))
        with (SliceOps.Hdr (Some backing) offset sliceLen capacity).
      cbn [SliceOps.len].
      lia.
  - exists (Memory.InterfaceValue None).
    split; [| split; [| split]].
    + intros growth heap.
      cbn [SliceOps.eval SliceOps.veval SliceOps.hdr_opt SliceOps.vargs].
      reflexivity.
    + reflexivity.
    + unfold Sem.vseq, GoSlices.vseq.
      rewrite Hlu.
      reflexivity.
    + unfold SliceOps.hdr_raw, Core.int64_half.
      cbn.
      lia.
Qed.

(**
  [check_tree_inv0] is the loop invariant for the intermediate-cursor scan loop of
  [checkTreeOwnedCompleteness].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
  Takes [env] ([E.env]) which is the current loop-head environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Definition check_tree_inv0
    (initEnv : E.env)
    (initHeap : Memory.heap)
    (env : E.env)
    (heap : Memory.heap) : Prop :=
  exists interVal secVal curVal limitVal cursorIdx,
    H.lookup "strict" env = Some (Memory.Leaf (Core.VBool true)) /\
    H.lookup "strict" initEnv = Some (Memory.Leaf (Core.VBool true)) /\
    H.lookup "intermediates" env = Some interVal /\
    H.lookup "sections" env = Some secVal /\
    H.lookup "cursors" env = Some curVal /\
    Memory.typed Memory.Interface interVal = true /\
    Memory.typed Memory.Interface secVal = true /\
    Memory.typed Memory.Interface curVal = true /\
    Z.of_nat (SliceOps.len (SliceOps.hdr_raw interVal)) =
      RSE.length (Sem.vseq initEnv "intermediates") /\
    Z.of_nat (SliceOps.len (SliceOps.hdr_raw interVal)) < Core.int64_half /\
    Z.of_nat (SliceOps.len (SliceOps.hdr_raw secVal)) < Core.int64_half /\
    Z.of_nat (SliceOps.len (SliceOps.hdr_raw curVal)) < Core.int64_half /\
    H.lookup "#t5" env = Some (Memory.Leaf (Core.VInt limitVal)) /\
    H.lookup "#t6" env = Some (Memory.Leaf (Core.VInt cursorIdx)) /\
    0 <= cursorIdx <= limitVal /\
    limitVal <= Z.of_nat (SliceOps.len (SliceOps.hdr_raw interVal)) /\
    limitVal <= Z.of_nat (SliceOps.len (SliceOps.hdr_raw curVal)) /\
    (exists vIdx, H.lookup "index" env = Some (Memory.Leaf (Core.VInt vIdx))) /\
    (exists v7, H.lookup "#t7" env = Some (Memory.Leaf (Core.VInt v7))) /\
    (exists v8,
       H.lookup "#t8" env = Some (Memory.WordValue (Words.Word Words.Uint32 v8)) /\
       Words.validb Words.Uint32 v8 = true) /\
    (exists v9, H.lookup "#t9" env = Some (Memory.Leaf (Core.VInt v9))) /\
    (exists vSlot, H.lookup "slot" env = Some (Memory.Leaf (Core.VInt vSlot))) /\
    (exists v10, H.lookup "#t10" env = Some (Memory.Leaf (Core.VInt v10))) /\
    (exists v16, H.lookup "#t16" env = Some (Memory.Leaf (Core.VBool v16))) /\
    (exists v11,
       H.lookup "#t11" env = Some (Memory.WordValue (Words.Word Words.Uint64 v11)) /\
       Words.validb Words.Uint64 v11 = true) /\
    (exists v12, H.lookup "#t12" env = Some (Memory.Leaf (Core.VInt v12))) /\
    (exists v13,
       H.lookup "#t13" env = Some (Memory.WordValue (Words.Word Words.Uint32 v13)) /\
       Words.validb Words.Uint32 v13 = true) /\
    (exists v14,
       H.lookup "#t14" env = Some (Memory.WordValue (Words.Word Words.Uint64 v14)) /\
       Words.validb Words.Uint64 v14 = true) /\
    (exists v15, H.lookup "#t15" env = Some (Memory.Leaf (Core.VBool v15))).

(**
  [check_tree_invs] attaches [check_tree_inv0] to loop 0 of
  [checkTreeOwnedCompleteness].

  Takes [fnName] ([string]) which identifies the function.
  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
*)
Local Definition check_tree_invs
    (fnName : string)
    (initEnv : E.env)
    (initHeap : Memory.heap) : Sem.invariants :=
  if String.eqb fnName "checkTreeOwnedCompleteness" then
    [(Sem.loop_of body "checkTreeOwnedCompleteness" 0,
      check_tree_inv0 initEnv initHeap)]
  else
    [].

(**
  [check_tree_tinvs] existentially abstracts the entry heap in [check_tree_inv0] for
  termination verification.

  Takes [fnName] ([string]) which identifies the function.
  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Definition check_tree_tinvs
    (fnName : string)
    (initEnv : E.env) : GoEffects.invariants :=
  if String.eqb fnName "checkTreeOwnedCompleteness" then
    [(Sem.loop_of body "checkTreeOwnedCompleteness" 0,
      fun env heap => exists initHeap, check_tree_inv0 initEnv initHeap env heap)]
  else
    [].

(**
  [check_tree_meas] supplies the strictly decreasing termination measure [#t5 - #t6] for
  loop 0 of [checkTreeOwnedCompleteness].

  Takes [fnName] ([string]) which identifies the function.
  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Definition check_tree_meas
    (fnName : string)
    (initEnv : E.env) : GoEffectsTotal.measures :=
  if String.eqb fnName "checkTreeOwnedCompleteness" then
    [(Sem.loop_of body "checkTreeOwnedCompleteness" 0,
      fun env _ => Sem.local_int env "#t5" - Sem.local_int env "#t6")]
  else
    [].

(**
  [check_tree_ranks] assigns a constant call-graph rank to [checkTreeOwnedCompleteness].

  Takes [fnName] ([string]) which identifies the function.
*)
Local Definition check_tree_ranks (fnName : string) : GoEffectsTotal.rank :=
  if String.eqb fnName "checkTreeOwnedCompleteness" then
    GoEffectsTotal.Rank 1 (fun _ _ => 0)
  else
    GoEffectsTotal.no_rank.

(**
  [lookup_update_same] simplifies looking up the just-updated variable.

  Takes [key] ([string]) which is the updated variable name.
  Takes [val] ([Memory.mem_value]) which is the stored value.
  Takes [env] ([E.env]) which is the prior environment.
*)
Local Lemma lookup_update_same
    (key : string)
    (val : Memory.mem_value)
    (env : E.env) :
  H.lookup key (H.update key val env) = Some val.
Proof.
  rewrite GoEffects.lookup_update, String.eqb_refl.
  reflexivity.
Qed.

(**
  [lookup_update_other] skips an unrelated environment update.

  Takes [queryKey] ([string]) which is the queried variable name.
  Takes [otherKey] ([string]) which is the updated variable name.
  Takes [val] ([Memory.mem_value]) which is the stored value.
  Takes [env] ([E.env]) which is the prior environment.
*)
Local Lemma lookup_update_other
    (queryKey otherKey : string)
    (val : Memory.mem_value)
    (env : E.env) :
  String.eqb queryKey otherKey = false ->
  H.lookup queryKey (H.update otherKey val env) = H.lookup queryKey env.
Proof.
  intros Hneq.
  rewrite GoEffects.lookup_update, Hneq.
  reflexivity.
Qed.

(**
  [assign_int_existing] writes an integer value into an existing integer local slot.

  Takes [name] ([string]) which is the local variable name.
  Takes [newVal] ([Z]) which is the new integer value.
  Takes [env] ([E.env]) which is the environment.
*)
Local Lemma assign_int_existing
    (name : string)
    (newVal : Z)
    (env : E.env) :
  (exists oldVal, H.lookup name env = Some (Memory.Leaf (Core.VInt oldVal))) ->
  StringOps4.assign_local name (Memory.Leaf (Core.VInt newVal)) env =
  Some (H.update name (Memory.Leaf (Core.VInt newVal)) env).
Proof.
  intros [oldVal Hlu].
  unfold StringOps4.assign_local.
  rewrite Hlu.
  reflexivity.
Qed.

(**
  [assign_bool_existing] writes a boolean value into an existing boolean local slot.

  Takes [name] ([string]) which is the local variable name.
  Takes [newVal] ([bool]) which is the new boolean value.
  Takes [env] ([E.env]) which is the environment.
*)
Local Lemma assign_bool_existing
    (name : string)
    (newVal : bool)
    (env : E.env) :
  (exists oldVal, H.lookup name env = Some (Memory.Leaf (Core.VBool oldVal))) ->
  StringOps4.assign_local name (Memory.Leaf (Core.VBool newVal)) env =
  Some (H.update name (Memory.Leaf (Core.VBool newVal)) env).
Proof.
  intros [oldVal Hlu].
  unfold StringOps4.assign_local.
  rewrite Hlu.
  reflexivity.
Qed.

(**
  [assign_word_existing] writes a valid word value into an existing word local slot of
  the same kind.

  Takes [name] ([string]) which is the local variable name.
  Takes [kind] ([Words.kind]) which is the word width and signedness.
  Takes [newVal] ([Z]) which is the new word integer value.
  Takes [env] ([E.env]) which is the environment.
*)
Local Lemma assign_word_existing
    (name : string)
    (kind : Words.kind)
    (newVal : Z)
    (env : E.env) :
  (exists oldVal,
     H.lookup name env = Some (Memory.WordValue (Words.Word kind oldVal)) /\
     Words.validb kind oldVal = true) ->
  Words.validb kind newVal = true ->
  StringOps4.assign_local name (Memory.WordValue (Words.Word kind newVal)) env =
  Some (H.update name (Memory.WordValue (Words.Word kind newVal)) env).
Proof.
  intros [oldVal [Hlu HoldValid]] HnewValid.
  unfold StringOps4.assign_local.
  rewrite Hlu.
  unfold StringOps4.H.same_shape, Words.value_validb.
  cbn [Words.value_kind Words.value_integer].
  rewrite HoldValid, HnewValid.
  destruct kind; reflexivity.
Qed.

(**
  [h_assign_int_existing] writes an integer value into an existing integer slot in
  [H.assign_local].

  Takes [name] ([string]) which is the local variable name.
  Takes [newVal] ([Z]) which is the new integer value.
  Takes [env] ([E.env]) which is the environment.
*)
Local Lemma h_assign_int_existing
    (name : string)
    (newVal : Z)
    (env : E.env) :
  (exists oldVal, H.lookup name env = Some (Memory.Leaf (Core.VInt oldVal))) ->
  H.assign_local name (Memory.Leaf (Core.VInt newVal)) env =
  Some (H.update name (Memory.Leaf (Core.VInt newVal)) env).
Proof.
  intros [oldVal Hlu].
  unfold H.assign_local.
  rewrite Hlu.
  reflexivity.
Qed.

(**
  [h_assign_bool_existing] writes a boolean value into an existing boolean slot in
  [H.assign_local].

  Takes [name] ([string]) which is the local variable name.
  Takes [newVal] ([bool]) which is the new boolean value.
  Takes [env] ([E.env]) which is the environment.
*)
Local Lemma h_assign_bool_existing
    (name : string)
    (newVal : bool)
    (env : E.env) :
  (exists oldVal, H.lookup name env = Some (Memory.Leaf (Core.VBool oldVal))) ->
  H.assign_local name (Memory.Leaf (Core.VBool newVal)) env =
  Some (H.update name (Memory.Leaf (Core.VBool newVal)) env).
Proof.
  intros [oldVal Hlu].
  unfold H.assign_local.
  rewrite Hlu.
  reflexivity.
Qed.

(**
  [h_assign_word_existing] writes a valid word value into an existing word slot of the
  same kind in [H.assign_local].

  Takes [name] ([string]) which is the local variable name.
  Takes [kind] ([Words.kind]) which is the word width and signedness.
  Takes [newVal] ([Z]) which is the new word integer value.
  Takes [env] ([E.env]) which is the environment.
*)
Local Lemma h_assign_word_existing
    (name : string)
    (kind : Words.kind)
    (newVal : Z)
    (env : E.env) :
  (exists oldVal,
     H.lookup name env = Some (Memory.WordValue (Words.Word kind oldVal)) /\
     Words.validb kind oldVal = true) ->
  Words.validb kind newVal = true ->
  H.assign_local name (Memory.WordValue (Words.Word kind newVal)) env =
  Some (H.update name (Memory.WordValue (Words.Word kind newVal)) env).
Proof.
  intros [oldVal [Hlu HoldValid]] HnewValid.
  unfold H.assign_local.
  rewrite Hlu.
  unfold H.same_shape, Words.value_validb.
  cbn [Words.value_kind Words.value_integer].
  rewrite HoldValid, HnewValid.
  destruct kind; reflexivity.
Qed.

(**
  [cword_u64_bounds] decomposes [SliceOps.cword] for [Words.Uint64] into its kind,
  validity, and unsigned 64-bit integer range.

  Takes [val] ([Memory.mem_value]) which is the conformed value.
*)
Local Lemma cword_u64_bounds (val : Memory.mem_value) :
  Words.value_kind (SliceOps.cword (Words.Word Words.Uint64 0) val) = Words.Uint64 /\
  Words.validb Words.Uint64
    (Words.value_integer (SliceOps.cword (Words.Word Words.Uint64 0) val)) = true /\
  0 <= Words.value_integer (SliceOps.cword (Words.Word Words.Uint64 0) val) <
       18446744073709551616.
Proof.
  assert (Hkind :
    Words.value_kind (SliceOps.cword (Words.Word Words.Uint64 0) val) = Words.Uint64).
  { rewrite SliceOps.cword_kind. reflexivity. }
  assert (Hvalid : Words.value_validb (SliceOps.cword (Words.Word Words.Uint64 0) val) = true).
  { apply SliceOps.cword_valid. vm_compute. reflexivity. }
  unfold Words.value_validb in Hvalid.
  rewrite Hkind in Hvalid.
  split; [exact Hkind |].
  split; [exact Hvalid |].
  apply Words.validb_true_iff in Hvalid.
  unfold Words.in_range in Hvalid.
  change (Words.lower_bound Words.Uint64) with 0 in Hvalid.
  change (Words.upper_bound Words.Uint64) with 18446744073709551616 in Hvalid.
  exact Hvalid.
Qed.

(**
  [wp_hfor_single] unfolds a single [E.HFor] statement in [GoEffectsExt.wp] by supplying
  the resolved loop invariant directly.

  Takes [prog] ([E.program]) through [inv] which are the loop parameters.
*)
Local Lemma wp_hfor_single
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (allowPanic : Prop)
    (strict : bool)
    (level : nat)
    (invs : GoEffects.invariants)
    (cond : E.expr)
    (loopBody post : E.stmt)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap)
    (inv : E.env -> Memory.heap -> Prop) :
  GoEffects.inv_lookup invs (E.HFor cond loopBody post) = inv ->
  inv env heap ->
  (forall env' heap',
     inv env' heap' ->
     GoEffects.agree (GoEffects.assigned (E.HFor cond loopBody post)) env env' ->
     match E.eval_expr prog cond env' with
     | Some (Memory.Leaf (Core.VBool true)) =>
         GoEffectsExt.wp prog specs allowPanic strict level invs loopBody
           (GoEffects.Posts
              (GoEffectsExt.wp prog specs allowPanic strict level invs post
                 (GoEffects.Posts inv (GoEffects.on_normal Q) (fun _ _ => False)) R)
              (GoEffects.on_normal Q)
              (GoEffectsExt.wp prog specs allowPanic strict level invs post
                 (GoEffects.Posts inv (GoEffects.on_normal Q) (fun _ _ => False)) R))
           R env' heap'
     | Some (Memory.Leaf (Core.VBool false)) => GoEffects.on_normal Q env' heap'
     | _ => GoEffects.stuck strict
     end) ->
  GoEffectsExt.wp prog specs allowPanic strict level invs
    (E.HFor cond loopBody post) Q R env heap.
Proof.
  intros Hlu Hinit Hstep.
  cbn [GoEffectsExt.wp].
  rewrite Hlu.
  split; [exact Hinit | exact Hstep].
Qed.

(**
  [twp_hseq_assoc] reassociates nested [E.HSeq] nodes in [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) through [heap] ([Memory.heap]) which are the
  [GoEffectsTotal.twp] parameters.
*)
Local Lemma twp_hseq_assoc
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (ranks : string -> GoEffectsTotal.rank)
    (level : nat)
    (cur : Z)
    (invs : GoEffects.invariants)
    (meas : GoEffectsTotal.measures)
    (s1 s2 s3 : E.stmt)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap) :
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HSeq s1 (E.HSeq s2 s3)) Q R env heap ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HSeq (E.HSeq s1 s2) s3) Q R env heap.
Proof.
  exact (fun H => H).
Qed.

(**
  [twp_hseq_step] exposes the first statement of an [E.HSeq] in [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) through [heap] ([Memory.heap]) which are the
  [GoEffectsTotal.twp] parameters.
*)
Local Lemma twp_hseq_step
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (ranks : string -> GoEffectsTotal.rank)
    (level : nat)
    (cur : Z)
    (invs : GoEffects.invariants)
    (meas : GoEffectsTotal.measures)
    (s1 s2 : E.stmt)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap) :
  GoEffectsTotal.twp prog specs ranks level cur invs meas s1
    (GoEffects.Posts
       (GoEffectsTotal.twp prog specs ranks level cur invs meas s2 Q R)
       (GoEffects.on_break Q)
       (GoEffects.on_continue Q))
    R env heap ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HSeq s1 s2) Q R env heap.
Proof.
  exact (fun H => H).
Qed.

(**
  [twp_hskip_single] discharges [E.HSkip] in [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) through [heap] ([Memory.heap]) which are the
  [GoEffectsTotal.twp] parameters.
*)
Local Lemma twp_hskip_single
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (ranks : string -> GoEffectsTotal.rank)
    (level : nat)
    (cur : Z)
    (invs : GoEffects.invariants)
    (meas : GoEffectsTotal.measures)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap) :
  GoEffects.on_normal Q env heap ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas E.HSkip Q R env heap.
Proof.
  exact (fun H => H).
Qed.

(**
  [twp_hassign_single] steps a single [E.HAssign] in [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) through [nextEnv] ([E.env]) which are the assignment
  components.
*)
Local Lemma twp_hassign_single
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (ranks : string -> GoEffectsTotal.rank)
    (level : nat)
    (cur : Z)
    (invs : GoEffects.invariants)
    (meas : GoEffectsTotal.measures)
    (name : string)
    (rhs : E.expr)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap)
    (val : Memory.mem_value)
    (nextEnv : E.env) :
  H.eval_expr (E.lower_expr prog env rhs) env = Some val ->
  StringOps4.assign_local name val env = Some nextEnv ->
  GoEffects.on_normal Q nextEnv heap ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HAssign name rhs) Q R env heap.
Proof.
  intros Heval Hassign Hnext.
  cbn [GoEffectsTotal.twp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec.
  cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute].
  rewrite Heval.
  unfold StringOps4.write_register.
  rewrite Hassign.
  exact Hnext.
Qed.

(**
  [twp_hnumeric_single] steps a single [E.HNumeric] in [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) through [nextEnv] ([E.env]) which are the numeric operation
  components.
*)
Local Lemma twp_hnumeric_single
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (ranks : string -> GoEffectsTotal.rank)
    (level : nat)
    (cur : Z)
    (invs : GoEffects.invariants)
    (meas : GoEffectsTotal.measures)
    (name : string)
    (op : Numeric.operation)
    (argExprs : list E.expr)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap)
    (argVals : list Memory.mem_value)
    (val : Memory.mem_value)
    (nextEnv : E.env) :
  E.eval_values prog argExprs env = Some argVals ->
  Numeric.eval op argVals = Numeric.Result val ->
  H.assign_local name val env = Some nextEnv ->
  GoEffects.on_normal Q nextEnv heap ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HNumeric name op argExprs) Q R env heap.
Proof.
  intros Heval Hnum Hassign Hnext.
  cbn [GoEffectsTotal.twp].
  rewrite Heval, Hnum, Hassign.
  exact Hnext.
Qed.

(**
  [twp_hif_single] steps a single [E.HIf] in [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) through [flag] ([bool]) which are the branch components.
*)
Local Lemma twp_hif_single
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (ranks : string -> GoEffectsTotal.rank)
    (level : nat)
    (cur : Z)
    (invs : GoEffects.invariants)
    (meas : GoEffectsTotal.measures)
    (cond : E.expr)
    (yesBranch noBranch : E.stmt)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap)
    (flag : bool) :
  E.eval_expr prog cond env = Some (Memory.Leaf (Core.VBool flag)) ->
  (if flag then
     GoEffectsTotal.twp prog specs ranks level cur invs meas yesBranch Q R env heap
   else
     GoEffectsTotal.twp prog specs ranks level cur invs meas noBranch Q R env heap) ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HIf cond yesBranch noBranch) Q R env heap.
Proof.
  intros Heval Hbranch.
  cbn [GoEffectsTotal.twp].
  rewrite Heval.
  destruct flag; exact Hbranch.
Qed.

(**
  [twp_hcall_slice_single] steps a single slice-intrinsic [E.HCall] in
  [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) through [argVals] ([list Memory.mem_value]) which are the
  call components.
*)
Local Lemma twp_hcall_slice_single
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (ranks : string -> GoEffectsTotal.rank)
    (level : nat)
    (cur : Z)
    (invs : GoEffects.invariants)
    (meas : GoEffectsTotal.measures)
    (names : list string)
    (fnId : string)
    (argExprs : list E.expr)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap)
    (op : SliceOps.op)
    (argVals : list Memory.mem_value) :
  SliceOps.slice_call prog fnId = Some op ->
  E.eval_values prog argExprs env = Some argVals ->
  (forall growth,
     match SliceOps.eval growth op argVals heap with
     | SliceOps.Values results nextHeap =>
         match StringOps4.assign_results names results env with
         | Some nextEnv => GoEffects.on_normal Q nextEnv nextHeap
         | None => True
         end
     | SliceOps.Panic _ => True
     | SliceOps.Ill => True
     end) ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HCall names fnId argExprs) Q R env heap.
Proof.
  intros Hop Heval Hbody.
  cbn [GoEffectsTotal.twp].
  rewrite Hop, Heval.
  unfold GoEffectsExt.swp5.
  intro growth.
  specialize (Hbody growth).
  destruct (SliceOps.eval growth op argVals heap) as [results nextHeap | payload |];
    [| exact Hbody | exact I].
  unfold GoEffectsExt.w_results, GoEffectsTotal.top_level.
  cbn [Nat.leb].
  exact Hbody.
Qed.

(**
  [twp_hfor_single] unfolds a single [E.HFor] in [GoEffectsTotal.twp] by supplying both
  the resolved loop invariant and measure directly.

  Takes [prog] ([E.program]) through [measure] which are the loop parameters.
*)
Local Lemma twp_hfor_single
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (ranks : string -> GoEffectsTotal.rank)
    (level : nat)
    (cur : Z)
    (invs : GoEffects.invariants)
    (meas : GoEffectsTotal.measures)
    (cond : E.expr)
    (loopBody post : E.stmt)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap)
    (inv : E.env -> Memory.heap -> Prop)
    (measure : E.env -> Memory.heap -> Z) :
  GoEffects.inv_lookup invs (E.HFor cond loopBody post) = inv ->
  GoEffectsTotal.meas_lookup meas (E.HFor cond loopBody post) = measure ->
  inv env heap ->
  (forall env' heap',
     inv env' heap' ->
     GoEffects.agree (GoEffects.assigned (E.HFor cond loopBody post)) env env' ->
     match E.eval_expr prog cond env' with
     | Some (Memory.Leaf (Core.VBool true)) =>
         (0 <= measure env' heap')%Z /\
         GoEffectsTotal.twp prog specs ranks level cur invs meas loopBody
           (GoEffects.Posts
              (GoEffectsTotal.twp prog specs ranks level cur invs meas post
                 (GoEffects.Posts
                    (fun env'' heap'' =>
                       inv env'' heap'' /\ (measure env'' heap'' < measure env' heap')%Z)
                    (GoEffects.on_normal Q)
                    (fun _ _ => False))
                 R)
              (GoEffects.on_normal Q)
              (GoEffectsTotal.twp prog specs ranks level cur invs meas post
                 (GoEffects.Posts
                    (fun env'' heap'' =>
                       inv env'' heap'' /\ (measure env'' heap'' < measure env' heap')%Z)
                    (GoEffects.on_normal Q)
                    (fun _ _ => False))
                 R))
           R env' heap'
     | Some (Memory.Leaf (Core.VBool false)) => GoEffects.on_normal Q env' heap'
     | _ => True
     end) ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HFor cond loopBody post) Q R env heap.
Proof.
  intros Hinv Hmeas Hinit Hstep.
  cbn [GoEffectsTotal.twp].
  rewrite Hinv, Hmeas.
  split; [exact Hinit | exact Hstep].
Qed.

(**
  [twp_hreturn_single] discharges [E.HReturn] in [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) through [vals] ([list Memory.mem_value]) which are the
  return components.
*)
Local Lemma twp_hreturn_single
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (ranks : string -> GoEffectsTotal.rank)
    (level : nat)
    (cur : Z)
    (invs : GoEffects.invariants)
    (meas : GoEffectsTotal.measures)
    (exprs : list E.expr)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap)
    (vals : list Memory.mem_value) :
  E.eval_values prog exprs env = Some vals ->
  R vals heap ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HReturn exprs) Q R env heap.
Proof.
  intros Heval Hret.
  cbn [GoEffectsTotal.twp].
  rewrite Heval.
  exact Hret.
Qed.

(**
  [check_tree_loop0_inv_eq] resolves loop 0 in [check_tree_invs].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
*)
Local Lemma check_tree_loop0_inv_eq (initEnv : E.env) (initHeap : Memory.heap) :
  GoEffects.inv_lookup (check_tree_invs "checkTreeOwnedCompleteness" initEnv initHeap)
    (Sem.loop_of body "checkTreeOwnedCompleteness" 0) =
  check_tree_inv0 initEnv initHeap.
Proof.
  unfold check_tree_invs.
  cbn [String.eqb Ascii.eqb Bool.eqb GoEffects.inv_lookup].
  replace (GoEffects.stmt_eqb
             (Sem.loop_of body "checkTreeOwnedCompleteness" 0)
             (Sem.loop_of body "checkTreeOwnedCompleteness" 0))
    with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(**
  [check_tree_loop0_tinv_eq] resolves loop 0 in [check_tree_tinvs].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Lemma check_tree_loop0_tinv_eq (initEnv : E.env) :
  GoEffects.inv_lookup (check_tree_tinvs "checkTreeOwnedCompleteness" initEnv)
    (Sem.loop_of body "checkTreeOwnedCompleteness" 0) =
  (fun env heap => exists initHeap, check_tree_inv0 initEnv initHeap env heap).
Proof.
  unfold check_tree_tinvs.
  cbn [String.eqb Ascii.eqb Bool.eqb GoEffects.inv_lookup].
  replace (GoEffects.stmt_eqb
             (Sem.loop_of body "checkTreeOwnedCompleteness" 0)
             (Sem.loop_of body "checkTreeOwnedCompleteness" 0))
    with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(**
  [check_tree_loop0_meas_eq] resolves loop 0 in [check_tree_meas].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Lemma check_tree_loop0_meas_eq (initEnv : E.env) :
  GoEffectsTotal.meas_lookup (check_tree_meas "checkTreeOwnedCompleteness" initEnv)
    (Sem.loop_of body "checkTreeOwnedCompleteness" 0) =
  (fun env _ => Sem.local_int env "#t5" - Sem.local_int env "#t6").
Proof.
  unfold check_tree_meas.
  cbn [String.eqb Ascii.eqb Bool.eqb GoEffectsTotal.meas_lookup].
  replace (GoEffects.stmt_eqb
             (Sem.loop_of body "checkTreeOwnedCompleteness" 0)
             (Sem.loop_of body "checkTreeOwnedCompleteness" 0))
    with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(**
  [ct_seq_wp] right-associates sequential statements and applies [wp_hseq_step].
*)
Local Ltac ct_seq_wp :=
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  apply wp_hseq_step.

(**
  [ct_seq_twp] right-associates sequential statements and applies [twp_hseq_step].
*)
Local Ltac ct_seq_twp :=
  repeat lazymatch goal with
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply twp_hseq_assoc
  end;
  apply twp_hseq_step.

(**
  [ct_lookup] simplifies nested [H.lookup]/[H.update] chains in the goal.
*)
Local Ltac ct_lookup :=
  repeat lazymatch goal with
  | |- context [H.lookup ?x (H.update ?y ?v ?e)] =>
      first
      [ rewrite (lookup_update_same x v e)
      | rewrite (lookup_update_other x y v e) by reflexivity ]
  end;
  cbn [H.lookup String.eqb Ascii.eqb Bool.eqb].

(**
  [ct_eval] evaluates side-effect-free expressions and validity predicates in the
  current environment.
*)
Local Ltac ct_eval :=
  unfold E.lower_expr;
  cbn [Memory.zero E.eval_values E.eval_expr H.eval_expr Core.eval_bin
       Words.typed Words.value_eqb Words.kind_eqb
       Words.value_kind Words.value_integer Words.of_Z option_map];
  ct_lookup;
  repeat match goal with
  | H : H.lookup ?k ?e = Some ?v |- context [H.lookup ?k ?e] => rewrite H
  end;
  cbn [Memory.zero E.eval_values E.eval_expr H.eval_expr Core.eval_bin
       Words.typed Words.value_eqb Words.kind_eqb
       Words.value_kind Words.value_integer Words.of_Z option_map];
  repeat match goal with
  | |- context [Memory.scalar_valid ?k ?z] =>
      replace (Memory.scalar_valid k z) with true by rh_valid_close
  | |- context [Words.value_validb ?v] =>
      replace (Words.value_validb v) with true by rh_valid_close
  end;
  cbn [andb orb option_map];
  reflexivity.

(**
  [ct_assign_flat] discharges a concrete local-variable assignment by computation.
*)
Local Ltac ct_assign_flat :=
  unfold StringOps4.assign_local, StringOps4.H.same_shape;
  cbn [Memory.zero H.lookup H.update String.eqb Ascii.eqb Bool.eqb
       Words.value_validb Words.kind_eqb Words.value_kind Words.value_integer];
  reflexivity.

(**
  [ct_assign] discharges an integer, boolean, or word local-variable assignment using
  existing binding witnesses from the loop invariant.
*)
Local Ltac ct_assign :=
  first
  [ apply assign_int_existing;
    first
    [ assumption
    | match goal with
      | H : exists v, H.lookup ?k ?e = Some (Memory.Leaf (Core.VInt v)) |-
          exists _, H.lookup ?k _ = _ =>
          let vv := fresh "v" in
          let Hlu := fresh "Hlu" in
          destruct H as [vv Hlu]; exists vv; ct_lookup; exact Hlu
      end
    | eexists; ct_lookup; try eassumption; reflexivity ]
  | apply assign_bool_existing;
    first
    [ assumption
    | match goal with
      | H : exists v, H.lookup ?k ?e = Some (Memory.Leaf (Core.VBool v)) |-
          exists _, H.lookup ?k _ = _ =>
          let vv := fresh "v" in
          let Hlu := fresh "Hlu" in
          destruct H as [vv Hlu]; exists vv; ct_lookup; exact Hlu
      end
    | eexists; ct_lookup; try eassumption; reflexivity ]
  | apply assign_word_existing;
    [ first
      [ assumption
      | match goal with
        | H : exists v, H.lookup ?k ?e = Some (Memory.WordValue (Words.Word ?wk v)) /\ _ |-
            exists _, H.lookup ?k _ = Some (Memory.WordValue (Words.Word ?wk _)) /\ _ =>
            let vv := fresh "v" in
            let Hlu := fresh "Hlu" in
            let Hval := fresh "Hval" in
            destruct H as [vv [Hlu Hval]];
            exists vv;
            split; [ct_lookup; exact Hlu | exact Hval]
        end
      | eexists;
        split;
        [ ct_lookup; try eassumption; reflexivity
        | first [eassumption | vm_compute; reflexivity] ] ]
    | first [eassumption | vm_compute; reflexivity] ]
  | apply h_assign_int_existing;
    first
    [ assumption
    | match goal with
      | H : exists v, H.lookup ?k ?e = Some (Memory.Leaf (Core.VInt v)) |-
          exists _, H.lookup ?k _ = _ =>
          let vv := fresh "v" in
          let Hlu := fresh "Hlu" in
          destruct H as [vv Hlu]; exists vv; ct_lookup; exact Hlu
      end
    | eexists; ct_lookup; try eassumption; reflexivity ]
  | apply h_assign_bool_existing;
    first
    [ assumption
    | match goal with
      | H : exists v, H.lookup ?k ?e = Some (Memory.Leaf (Core.VBool v)) |-
          exists _, H.lookup ?k _ = _ =>
          let vv := fresh "v" in
          let Hlu := fresh "Hlu" in
          destruct H as [vv Hlu]; exists vv; ct_lookup; exact Hlu
      end
    | eexists; ct_lookup; try eassumption; reflexivity ]
  | apply h_assign_word_existing;
    [ first
      [ assumption
      | match goal with
        | H : exists v, H.lookup ?k ?e = Some (Memory.WordValue (Words.Word ?wk v)) /\ _ |-
            exists _, H.lookup ?k _ = Some (Memory.WordValue (Words.Word ?wk _)) /\ _ =>
            let vv := fresh "v" in
            let Hlu := fresh "Hlu" in
            let Hval := fresh "Hval" in
            destruct H as [vv [Hlu Hval]];
            exists vv;
            split; [ct_lookup; exact Hlu | exact Hval]
        end
      | eexists;
        split;
        [ ct_lookup; try eassumption; reflexivity
        | first [eassumption | vm_compute; reflexivity] ] ]
    | first [eassumption | vm_compute; reflexivity] ] ].

(**
  [ct_close_inv0] re-establishes all conjuncts of the loop invariant [check_tree_inv0]
  after entering or completing an iteration.
*)
Local Ltac ct_close_inv0 :=
  split; [ct_lookup; first [assumption | reflexivity] |];
  split;
    [ first
        [ assumption
        | ct_lookup; reflexivity
        | match goal with
          | |- H.lookup _ ?ie = _ => unfold ie; ct_lookup; reflexivity
          end ]
    |];
  split; [ct_lookup; first [assumption | reflexivity] |];
  split; [ct_lookup; first [assumption | reflexivity] |];
  split; [ct_lookup; first [assumption | reflexivity] |];
  split; [assumption |];
  split; [assumption |];
  split; [assumption |];
  split; [assumption |];
  split; [assumption |];
  split; [assumption |];
  split; [assumption |];
  split; [ct_lookup; first [assumption | reflexivity] |];
  split; [ct_lookup; reflexivity |];
  split; [lia |];
  split; [lia |];
  split; [lia |];
  split;
    [ eexists; ct_lookup; first [reflexivity | eassumption]
    |];
  split;
    [ eexists; ct_lookup; first [reflexivity | eassumption]
    |];
  split;
    [ eexists;
      split;
      [ ct_lookup; first [reflexivity | eassumption]
      | first [assumption | vm_compute; reflexivity] ]
    |];
  split;
    [ eexists; ct_lookup; first [reflexivity | eassumption]
    |];
  split;
    [ eexists; ct_lookup; first [reflexivity | eassumption]
    |];
  split;
    [ eexists; ct_lookup; first [reflexivity | eassumption]
    |];
  split;
    [ eexists; ct_lookup; first [reflexivity | eassumption]
    |];
  split;
    [ eexists;
      split;
      [ ct_lookup; first [reflexivity | eassumption]
      | first [assumption | vm_compute; reflexivity] ]
    |];
  split;
    [ eexists; ct_lookup; first [reflexivity | eassumption]
    |];
  split;
    [ eexists;
      split;
      [ ct_lookup; first [reflexivity | eassumption]
      | first [assumption | vm_compute; reflexivity] ]
    |];
  split;
    [ eexists;
      split;
      [ ct_lookup; first [reflexivity | eassumption]
      | first [assumption | vm_compute; reflexivity] ]
    |];
  eexists; ct_lookup; first [reflexivity | eassumption].

(**
  [ct_step_loop0_wp] discharges one iteration and exit of the main loop of
  [checkTreeOwnedCompleteness] under partial-correctness weakest preconditions.

  Takes [HvseqEq] which equates the entry [ownedIndices] length to the initial count.
*)
Local Ltac ct_step_loop0_wp HvseqEq :=
  intros env0 h0 (iv0 & sv0 & cv0 & lim0 & idx0 &
                  Hst0 & HstInit0 & Hiv0 & Hsv0 & Hcv0 &
                  HivTy0 & HsvTy0 & HcvTy0 & HivLenEq0 & HivLenLt0 &
                  HsvLenLt0 & HcvLenLt0 & Ht5_0 & Ht6_0 &
                  HidxB0 & HlimI0 & HlimC0 &
                  Hindex0 & Ht7_0 & Ht8_0 & Ht9_0 & Hslot0 & Ht10_0 &
                  Ht16_0 & Ht11_0 & Ht12_0 & Ht13_0 & Ht14_0 & Ht15_0) _;
  cbn [E.eval_expr H.eval_expr];
  rewrite Ht6_0, Ht5_0;
  cbn [Core.eval_bin];
  destruct (idx0 <? lim0)%Z eqn:Hloop; rh_bool_full;
  [ ct_seq_wp;
    eapply wp_hassign_single; [reflexivity | ct_eval | ct_assign | cbn [GoEffects.on_normal]];
    ct_seq_wp;
    eapply wp_hassign_single; [reflexivity | ct_eval | ct_assign | cbn [GoEffects.on_normal]];
    ct_seq_wp;
    eapply wp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | ct_eval
      | intro g6;
        cbn [SliceOps.eval SliceOps.veval];
        unfold SliceOps.in_range;
        replace ((0 <=? idx0) && (idx0 <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw iv0))))%bool
          with true by (rh_bool_full; lia);
        cbv zeta iota;
        cbn [Memory.zero];
        unfold Words.of_Z;
        assert (Hz0 : Words.normalize Words.Uint32 0 = 0) by reflexivity;
        rewrite ?Hz0;
        clear Hz0;
        rewrite SliceOps.conform_word_eq;
        match goal with
        | |- context [SliceOps.cword (Words.Word Words.Uint32 0) ?x] =>
            destruct (cword_u32_bounds x) as (HslotKind & HslotVal & HslotB);
            set (slotW := SliceOps.cword (Words.Word Words.Uint32 0) x) in *;
            destruct slotW as [sk slotZ];
            unfold Words.value_validb in HslotVal;
            cbn [Words.value_kind Words.value_integer] in HslotKind, HslotVal, HslotB;
            subst sk
        end;
        erewrite assign_results_one by ct_assign;
        cbn [GoEffects.on_normal] ];
    ct_seq_wp;
    eapply wp_hnumeric_single;
      [ ct_eval
      | rh_step_numeric_eval
      | ct_assign
      | cbn [GoEffects.on_normal] ];
    try rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half in *; lia);
    ct_seq_wp;
    eapply wp_hassign_single; [reflexivity | ct_eval | ct_assign | cbn [GoEffects.on_normal]];
    ct_seq_wp;
    eapply wp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | ct_eval
      | intro g7; cbn [SliceOps.eval]; unfold SliceOps.vint;
        erewrite assign_results_one by ct_assign;
        cbn [GoEffects.on_normal] ];
    ct_seq_wp;
    eapply wp_hassign_single; [reflexivity | ct_eval | ct_assign | cbn [GoEffects.on_normal]];
    ct_seq_wp;
    eapply wp_hif_single; [ct_eval |];
    match goal with
    | |- context [if (?a <=? ?b)%Z then _ else _] =>
        destruct (a <=? b)%Z eqn:Hoob
    end;
    rh_bool_full;
    [ apply wp_hskip_single;
      cbn [GoEffects.on_normal];
      eapply wp_hif_single; [ct_eval |];
      eapply wp_hreturn_single; [ct_eval |];
      cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold check_tree_post;
      rh_unfold_sem;
      rewrite <- HvseqEq;
      split;
        [ intros Hns; exfalso; apply Hns; reflexivity
        |];
      intros _;
      lia
    | ct_seq_wp;
      eapply wp_hcall_slice_single;
        [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
        | ct_eval
        | intro g8;
          cbn [SliceOps.eval SliceOps.veval];
          unfold SliceOps.in_range;
          replace
            ((0 <=? idx0) && (idx0 <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw cv0))))%bool
            with true by (rh_bool_full; lia);
          cbv zeta iota;
          cbn [Memory.zero];
          unfold Words.of_Z;
          assert (Hz0 : Words.normalize Words.Uint64 0 = 0) by reflexivity;
          rewrite ?Hz0;
          clear Hz0;
          rewrite SliceOps.conform_word_eq;
          match goal with
          | |- context [SliceOps.cword (Words.Word Words.Uint64 0) ?x] =>
              destruct (cword_u64_bounds x) as (HcurKind & HcurVal & HcurB);
              set (curW := SliceOps.cword (Words.Word Words.Uint64 0) x) in *;
              destruct curW as [ck curZ];
              cbn [Words.value_kind Words.value_integer] in HcurKind, HcurVal, HcurB;
              subst ck
          end;
          erewrite assign_results_one by ct_assign;
          cbn [GoEffects.on_normal] ];
      ct_seq_wp;
      eapply wp_hassign_single;
        [reflexivity | ct_eval | ct_assign | cbn [GoEffects.on_normal]];
      ct_seq_wp;
      eapply wp_hcall_slice_single;
        [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
        | ct_eval
        | intro g9;
          cbn [SliceOps.eval SliceOps.veval];
          unfold SliceOps.in_range;
          match goal with
          | |- context [((0 <=? ?s) &&
                         (?s <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw sv0))))%bool] =>
              replace
                ((0 <=? s) && (s <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw sv0))))%bool
                with true by (rh_bool_full; lia)
          end;
          cbv zeta iota;
          cbn [Memory.zero];
          unfold Words.of_Z;
          assert (Hz0 : Words.normalize Words.Uint32 0 = 0) by reflexivity;
          rewrite ?Hz0;
          clear Hz0;
          rewrite SliceOps.conform_word_eq;
          match goal with
          | |- context [SliceOps.cword (Words.Word Words.Uint32 0) ?x] =>
              destruct (cword_u32_bounds x) as (HcntKind & HcntVal & HcntB);
              set (cntW := SliceOps.cword (Words.Word Words.Uint32 0) x) in *;
              destruct cntW as [cntk cntZ];
              unfold Words.value_validb in HcntVal;
              cbn [Words.value_kind Words.value_integer] in HcntKind, HcntVal, HcntB;
              subst cntk;
              assert (HcntVal64 : Words.validb Words.Uint64 cntZ = true)
                by (apply Words.validb_true_iff; unfold Words.in_range;
                    change (Words.lower_bound Words.Uint64) with 0;
                    change (Words.upper_bound Words.Uint64) with 18446744073709551616; lia)
          end;
          erewrite assign_results_one by ct_assign;
          cbn [GoEffects.on_normal] ];
      ct_seq_wp;
      eapply wp_hnumeric_single;
        [ ct_eval
        | rh_step_numeric_eval
        | try rewrite rh_normalize_uint64_id by lia;
          ct_assign
        | cbn [GoEffects.on_normal] ];
      try rewrite rh_normalize_uint64_id by lia;
      ct_seq_wp;
      eapply wp_hnumeric_single;
        [ ct_eval
        | rh_step_numeric_eval
        | ct_assign
        | cbn [GoEffects.on_normal] ];
      ct_seq_wp;
      eapply wp_hassign_single;
        [reflexivity | ct_eval | ct_assign | cbn [GoEffects.on_normal]];
      eapply wp_hif_single; [ct_eval |];
      match goal with
      | |- context [if Bool.eqb (?a =? ?b) false then _ else _] =>
          destruct (Bool.eqb (a =? b) false) eqn:Hneq
      end; rh_bool_full;
      [ eapply wp_hreturn_single; [ct_eval |];
        cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post EntryHeap.with_entry];
        split; [rh_values_match_close |];
        unfold check_tree_post;
        rh_unfold_sem;
        rewrite <- HvseqEq;
        split;
          [ intros Hns; exfalso; apply Hns; reflexivity
          |];
        intros _;
        lia
      | apply wp_hskip_single;
        cbn [GoEffects.on_normal];
        eapply wp_hassign_single;
          [reflexivity | ct_eval | ct_assign | cbn [GoEffects.on_normal]];
        try rewrite Core.normalize64_identity
          by (unfold Core.signed64, Core.int64_half in *; lia);
        exists iv0, sv0, cv0, lim0, (idx0 + 1);
        ct_close_inv0 ] ]
  | eapply wp_hreturn_single; [ct_eval |];
    cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post EntryHeap.with_entry];
    split; [rh_values_match_close |];
    unfold check_tree_post;
    rh_unfold_sem;
    split;
      [ intros _; reflexivity
      | intros Hfalse; exfalso; apply Hfalse; reflexivity ] ].

(**
  [ct_step_loop0_twp] discharges one iteration and exit of the main loop of
  [checkTreeOwnedCompleteness] under total-correctness weakest preconditions.
*)
Local Ltac ct_step_loop0_twp :=
  intros env0 h0 [hInit0 (iv0 & sv0 & cv0 & lim0 & idx0 &
                          Hst0 & HstInit0 & Hiv0 & Hsv0 & Hcv0 &
                          HivTy0 & HsvTy0 & HcvTy0 & HivLenEq0 & HivLenLt0 &
                          HsvLenLt0 & HcvLenLt0 & Ht5_0 & Ht6_0 &
                          HidxB0 & HlimI0 & HlimC0 &
                          Hindex0 & Ht7_0 & Ht8_0 & Ht9_0 & Hslot0 & Ht10_0 &
                          Ht16_0 & Ht11_0 & Ht12_0 & Ht13_0 & Ht14_0 & Ht15_0)] _;
  cbn [E.eval_expr H.eval_expr];
  rewrite Ht6_0, Ht5_0;
  cbn [Core.eval_bin];
  destruct (idx0 <? lim0)%Z eqn:Hloop; rh_bool_full;
  [ split;
    [ unfold Sem.local_int, GoEffects.local_int, GoEffects.int;
      rewrite Ht5_0, Ht6_0;
      cbn [GoEffects.int_of];
      lia
    | ct_seq_twp;
      eapply twp_hassign_single; [ct_eval | ct_assign | cbn [GoEffects.on_normal]];
      ct_seq_twp;
      eapply twp_hassign_single; [ct_eval | ct_assign | cbn [GoEffects.on_normal]];
      ct_seq_twp;
      eapply twp_hcall_slice_single;
        [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
        | ct_eval
        | intro g6;
          cbn [SliceOps.eval SliceOps.veval];
          unfold SliceOps.in_range;
          replace
            ((0 <=? idx0) && (idx0 <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw iv0))))%bool
            with true by (rh_bool_full; lia);
          cbv zeta iota;
          cbn [Memory.zero];
          unfold Words.of_Z;
          assert (Hz0 : Words.normalize Words.Uint32 0 = 0) by reflexivity;
          rewrite ?Hz0;
          clear Hz0;
          rewrite SliceOps.conform_word_eq;
          match goal with
          | |- context [SliceOps.cword (Words.Word Words.Uint32 0) ?x] =>
              destruct (cword_u32_bounds x) as (HslotKind & HslotVal & HslotB);
              set (slotW := SliceOps.cword (Words.Word Words.Uint32 0) x) in *;
              destruct slotW as [sk slotZ];
              unfold Words.value_validb in HslotVal;
              cbn [Words.value_kind Words.value_integer] in HslotKind, HslotVal, HslotB;
              subst sk
          end;
          erewrite assign_results_one by ct_assign;
          cbn [GoEffects.on_normal] ];
      ct_seq_twp;
      eapply twp_hnumeric_single;
        [ ct_eval
        | rh_step_numeric_eval
        | ct_assign
        | cbn [GoEffects.on_normal] ];
      try rewrite Core.normalize64_identity
        by (unfold Core.signed64, Core.int64_half in *; lia);
      ct_seq_twp;
      eapply twp_hassign_single; [ct_eval | ct_assign | cbn [GoEffects.on_normal]];
      ct_seq_twp;
      eapply twp_hcall_slice_single;
        [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
        | ct_eval
        | intro g7; cbn [SliceOps.eval]; unfold SliceOps.vint;
          erewrite assign_results_one by ct_assign;
          cbn [GoEffects.on_normal] ];
      ct_seq_twp;
      eapply twp_hassign_single; [ct_eval | ct_assign | cbn [GoEffects.on_normal]];
      ct_seq_twp;
      eapply twp_hif_single; [ct_eval |];
      match goal with
    | |- context [if (?a <=? ?b)%Z then _ else _] =>
        destruct (a <=? b)%Z eqn:Hoob
    end;
      rh_bool_full;
      [ apply twp_hskip_single;
        cbn [GoEffects.on_normal];
        eapply twp_hif_single; [ct_eval |];
        eapply twp_hreturn_single; [ct_eval | exact I]
      | ct_seq_twp;
        eapply twp_hcall_slice_single;
          [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
          | ct_eval
          | intro g8;
            cbn [SliceOps.eval SliceOps.veval];
            unfold SliceOps.in_range;
            replace
              ((0 <=? idx0) && (idx0 <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw cv0))))%bool
              with true by (rh_bool_full; lia);
            cbv zeta iota;
            cbn [Memory.zero];
            unfold Words.of_Z;
            assert (Hz0 : Words.normalize Words.Uint64 0 = 0) by reflexivity;
            rewrite ?Hz0;
            clear Hz0;
            rewrite SliceOps.conform_word_eq;
            match goal with
            | |- context [SliceOps.cword (Words.Word Words.Uint64 0) ?x] =>
                destruct (cword_u64_bounds x) as (HcurKind & HcurVal & HcurB);
                set (curW := SliceOps.cword (Words.Word Words.Uint64 0) x) in *;
                destruct curW as [ck curZ];
                cbn [Words.value_kind Words.value_integer] in HcurKind, HcurVal, HcurB;
                subst ck
            end;
            erewrite assign_results_one by ct_assign;
            cbn [GoEffects.on_normal] ];
        ct_seq_twp;
        eapply twp_hassign_single; [ct_eval | ct_assign | cbn [GoEffects.on_normal]];
        ct_seq_twp;
        eapply twp_hcall_slice_single;
          [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
          | ct_eval
          | intro g9;
            cbn [SliceOps.eval SliceOps.veval];
            unfold SliceOps.in_range;
            match goal with
            | |- context [((0 <=? ?s) &&
                           (?s <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw sv0))))%bool] =>
                replace
                  ((0 <=? s) && (s <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw sv0))))%bool
                  with true by (rh_bool_full; lia)
            end;
            cbv zeta iota;
            cbn [Memory.zero];
            unfold Words.of_Z;
            assert (Hz0 : Words.normalize Words.Uint32 0 = 0) by reflexivity;
            rewrite ?Hz0;
            clear Hz0;
            rewrite SliceOps.conform_word_eq;
            match goal with
            | |- context [SliceOps.cword (Words.Word Words.Uint32 0) ?x] =>
                destruct (cword_u32_bounds x) as (HcntKind & HcntVal & HcntB);
                set (cntW := SliceOps.cword (Words.Word Words.Uint32 0) x) in *;
                destruct cntW as [cntk cntZ];
                unfold Words.value_validb in HcntVal;
                cbn [Words.value_kind Words.value_integer] in HcntKind, HcntVal, HcntB;
                subst cntk;
                assert (HcntVal64 : Words.validb Words.Uint64 cntZ = true)
                  by (apply Words.validb_true_iff; unfold Words.in_range;
                      change (Words.lower_bound Words.Uint64) with 0;
                      change (Words.upper_bound Words.Uint64) with 18446744073709551616; lia)
            end;
            erewrite assign_results_one by ct_assign;
            cbn [GoEffects.on_normal] ];
        ct_seq_twp;
        eapply twp_hnumeric_single;
          [ ct_eval
          | rh_step_numeric_eval
          | try rewrite rh_normalize_uint64_id by lia;
            ct_assign
          | cbn [GoEffects.on_normal] ];
        try rewrite rh_normalize_uint64_id by lia;
        ct_seq_twp;
        eapply twp_hnumeric_single;
          [ ct_eval
          | rh_step_numeric_eval
          | ct_assign
          | cbn [GoEffects.on_normal] ];
        ct_seq_twp;
        eapply twp_hassign_single; [ct_eval | ct_assign | cbn [GoEffects.on_normal]];
        eapply twp_hif_single; [ct_eval |];
        match goal with
      | |- context [if Bool.eqb (?a =? ?b) false then _ else _] =>
          destruct (Bool.eqb (a =? b) false) eqn:Hneq
      end; rh_bool_full;
        [ eapply twp_hreturn_single; [ct_eval | exact I]
        | apply twp_hskip_single;
          cbn [GoEffects.on_normal];
          eapply twp_hassign_single; [ct_eval | ct_assign | cbn [GoEffects.on_normal]];
          try rewrite Core.normalize64_identity
            by (unfold Core.signed64, Core.int64_half in *; lia);
          split;
          [ exists hInit0, iv0, sv0, cv0, lim0, (idx0 + 1);
            ct_close_inv0
          | unfold Sem.local_int, GoEffects.local_int, GoEffects.int;
            ct_lookup;
            rewrite Ht5_0, Ht6_0;
            cbn [GoEffects.int_of];
            lia ] ] ] ]
  | eapply twp_hreturn_single; [ct_eval | exact I] ].

(**
  [check_tree_all] discharges contract correctness, panic-freedom, and progress for
  [checkTreeOwnedCompleteness] in a single [EntryHeap] pass.
*)
Local Lemma check_tree_all :
  EntryHeap.holds body check_tree_pre check_tree_post /\
  EntryHeap.never_panics body check_tree_pre /\
  EntryHeap.never_stuck body check_tree_pre.
Proof.
  eapply (entry_all_of_vc body check_tree_pre check_tree_post
            rh_specs check_tree_invs).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre check_tree_pre.
    match goal with
    | HluS : H.lookup "strict" a = Some (Memory.Leaf (Core.VBool ?sVal)),
      HluI : H.lookup "intermediates" a = Some ?rawI,
      HluSec : H.lookup "sections" a = Some ?rawSec,
      HluC : H.lookup "cursors" a = Some ?rawC,
      HtyI : Memory.typed Memory.Interface ?rawI = true,
      HtySec : Memory.typed Memory.Interface ?rawSec = true,
      HtyC : Memory.typed Memory.Interface ?rawC = true,
      HregI : GoSlices.vslice_reg h a "intermediates",
      HregSec : GoSlices.vslice_reg h a "sections",
      HregC : GoSlices.vslice_reg h a "cursors" |- _ =>
        destruct (vslice_own_view h a "intermediates" rawI HluI HregI)
          as (ownI & HownI & HownITy & HlenIEq & HlenILt);
        destruct (vslice_own_view h a "sections" rawSec HluSec HregSec)
          as (ownSec & HownSec & HownSecTy & _ & HlenSecLt);
        destruct (vslice_own_view h a "cursors" rawC HluC HregC)
          as (ownC & HownC & HownCTy & _ & HlenCLt);
        pose proof HtyI as HtyI0;
        pose proof HtySec as HtySec0;
        pose proof HtyC as HtyC0;
        pose (initEnv := [("strict", Memory.Leaf (Core.VBool sVal));
                          ("intermediates", rawI);
                          ("sections", rawSec);
                          ("cursors", rawC)]);
        assert (HvseqEq : Sem.vseq initEnv "intermediates" = Sem.vseq a "intermediates")
          by (unfold Sem.vseq, GoSlices.vseq, initEnv;
              cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
              rewrite HluI; reflexivity)
    end.
    ct_seq_wp.
    eapply wp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | rh_step_eval
      | intro g1; rewrite HownI;
        erewrite assign_results_one by
          (unfold StringOps4.assign_local; cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
           rewrite (same_shape_interface _ _ HtyI0 HownITy);
           cbn [H.update String.eqb Ascii.eqb Bool.eqb]; reflexivity);
        cbn [GoEffects.on_normal] ].
    ct_seq_wp.
    eapply wp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | ct_eval
      | intro g2; rewrite HownSec;
        erewrite assign_results_one by
          (unfold StringOps4.assign_local; cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
           rewrite (same_shape_interface _ _ HtySec0 HownSecTy);
           cbn [H.update String.eqb Ascii.eqb Bool.eqb]; reflexivity);
        cbn [GoEffects.on_normal] ].
    ct_seq_wp.
    eapply wp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | ct_eval
      | intro g3; rewrite HownC;
        erewrite assign_results_one by
          (unfold StringOps4.assign_local; cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
           rewrite (same_shape_interface _ _ HtyC0 HownCTy);
           cbn [H.update String.eqb Ascii.eqb Bool.eqb]; reflexivity);
        cbn [GoEffects.on_normal] ].
    ct_seq_wp.
    eapply wp_hif_single; [ct_eval |].
    match goal with
    | |- (if Bool.eqb ?sb false then _ else _) => destruct sb
    end; cbn [Bool.eqb].
    + apply wp_hskip_single.
      cbn [GoEffects.on_normal].
      ct_seq_wp.
      eapply wp_hcall_slice_single;
        [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
        | ct_eval
        | intro g4; cbn [SliceOps.eval]; unfold SliceOps.vint;
          erewrite assign_results_one by ct_assign_flat;
          cbn [GoEffects.on_normal] ].
      ct_seq_wp.
      eapply wp_hassign_single;
        [reflexivity | ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]].
      ct_seq_wp.
      eapply wp_hcall_slice_single;
        [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
        | ct_eval
        | intro g5; cbn [SliceOps.eval]; unfold SliceOps.vint;
          erewrite assign_results_one by ct_assign_flat;
          cbn [GoEffects.on_normal] ].
      ct_seq_wp.
      eapply wp_hassign_single;
        [reflexivity | ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]].
      ct_seq_wp.
      eapply wp_hassign_single;
        [reflexivity | ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]].
      ct_seq_wp.
      eapply wp_hif_single; [ct_eval |].
      destruct (Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownC)) <?
                Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownI)))%Z eqn:Hmin;
        rh_bool_full.
      all: lazymatch goal with
        | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HAssign _ _) _ _ _ _ =>
            eapply wp_hassign_single;
            [reflexivity | ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]]
        | |- GoEffectsExt.wp _ _ _ _ _ _ E.HSkip _ _ _ _ =>
            apply wp_hskip_single; cbn [GoEffects.on_normal]
        end.
      all: repeat lazymatch goal with
        | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
            apply GoEffectsExt.wp_hseq_assoc_ext
        | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HAssign _ _) _) _ _ _ _ =>
            apply wp_hseq_step;
            eapply wp_hassign_single;
            [reflexivity | ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]]
        end.
      all: ct_seq_wp;
           eapply wp_hfor_single; [exact (check_tree_loop0_inv_eq initEnv h) | |].
      * exists ownI, ownSec, ownC, (Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownC))), 0.
        rewrite HvseqEq; ct_close_inv0.
      * ct_step_loop0_wp HvseqEq.
      * exists ownI, ownSec, ownC, (Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownI))), 0.
        rewrite HvseqEq; ct_close_inv0.
      * ct_step_loop0_wp HvseqEq.
    + eapply wp_hreturn_single; [ct_eval |].
      cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post EntryHeap.with_entry].
      split; [rh_values_match_close |].
      unfold check_tree_post.
      rh_unfold_sem.
      split;
        [ intros _; reflexivity
        | intros Hfalse; exfalso; apply Hfalse; reflexivity ].
Qed.

(**
  [check_tree_term] proves termination of [checkTreeOwnedCompleteness] from every valid
  entry heap using the strictly decreasing measure [#t5 - #t6].
*)
Local Lemma check_tree_term : goal_3.
Proof.
  unfold goal_3.
  apply (GoEffectsTotal.terminates_from_heap_of_tvc body _ rh_specs
           check_tree_tinvs check_tree_meas check_tree_ranks).
  cbn [GoEffectsTotal.tprogram_vc GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsTotal.tfn_vc, check_tree_tinvs, check_tree_meas, check_tree_ranks.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb
       GoEffectsTotal.rank_level GoEffectsTotal.rank_measure].
  split; [reflexivity |].
  intros a vals rho0 Hargs Hprep h Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  cbn [GoEffects.arg_values] in Hargs.
  destruct (H.lookup "strict" a) as [vStrict |] eqn:HluS; [| discriminate Hargs].
  destruct (H.lookup "intermediates" a) as [rawI |] eqn:HluI; [| discriminate Hargs].
  destruct (H.lookup "sections" a) as [rawSec |] eqn:HluSec; [| discriminate Hargs].
  destruct (H.lookup "cursors" a) as [rawC |] eqn:HluC; [| discriminate Hargs].
  cbn [option_map] in Hargs.
  injection Hargs as <-.
  unfold E.prepare_function, body, GoSlices.mk_func, exported_entry in Hprep.
  cbn -[H.values_match E.function_metadata_valid] in Hprep.
  replace (E.function_metadata_valid exported_program _) with true in Hprep
    by (vm_compute; reflexivity).
  cbn -[H.values_match] in Hprep.
  change (H.values_match [] []) with true in Hprep.
  cbn -[H.values_match] in Hprep.
  destruct (H.values_match [vStrict; rawI; rawSec; rawC]
              [Memory.Scalar Core.TBool; Memory.Interface; Memory.Interface; Memory.Interface])
    eqn:Hvm; [| discriminate Hprep].
  inversion Hprep; subst; clear Hprep.
  cbn [H.values_match] in Hvm.
  apply Bool.andb_true_iff in Hvm; destruct Hvm as [HtyS Hvm].
  apply Bool.andb_true_iff in Hvm; destruct Hvm as [HtyI Hvm].
  apply Bool.andb_true_iff in Hvm; destruct Hvm as [HtySec Hvm].
  apply Bool.andb_true_iff in Hvm; destruct Hvm as [HtyC _].
  destruct (EntryHeap.typed_bool_inv _ HtyS) as [sVal ->].
  destruct Hpre as (_ & HregI & _ & HregSec & _ & HregC & _).
  destruct (vslice_own_view h a "intermediates" rawI HluI HregI)
    as (ownI & HownI & HownITy & HlenIEq & HlenILt).
  destruct (vslice_own_view h a "sections" rawSec HluSec HregSec)
    as (ownSec & HownSec & HownSecTy & _ & HlenSecLt).
  destruct (vslice_own_view h a "cursors" rawC HluC HregC)
    as (ownC & HownC & HownCTy & _ & HlenCLt).
  pose (initEnv := [("strict", Memory.Leaf (Core.VBool sVal));
                    ("intermediates", rawI);
                    ("sections", rawSec);
                    ("cursors", rawC)]).
  assert (HvseqEq : Sem.vseq initEnv "intermediates" = Sem.vseq a "intermediates")
    by (unfold Sem.vseq, GoSlices.vseq, initEnv;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        rewrite HluI; reflexivity).
  ct_seq_twp.
  eapply twp_hcall_slice_single;
    [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
    | rh_step_eval
    | intro g1; rewrite HownI;
      erewrite assign_results_one by
        (unfold StringOps4.assign_local; cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
         rewrite (same_shape_interface _ _ HtyI HownITy);
         cbn [H.update String.eqb Ascii.eqb Bool.eqb]; reflexivity);
      cbn [GoEffects.on_normal] ].
  ct_seq_twp.
  eapply twp_hcall_slice_single;
    [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
    | ct_eval
    | intro g2; rewrite HownSec;
      erewrite assign_results_one by
        (unfold StringOps4.assign_local; cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
         rewrite (same_shape_interface _ _ HtySec HownSecTy);
         cbn [H.update String.eqb Ascii.eqb Bool.eqb]; reflexivity);
      cbn [GoEffects.on_normal] ].
  ct_seq_twp.
  eapply twp_hcall_slice_single;
    [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
    | ct_eval
    | intro g3; rewrite HownC;
      erewrite assign_results_one by
        (unfold StringOps4.assign_local; cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
         rewrite (same_shape_interface _ _ HtyC HownCTy);
         cbn [H.update String.eqb Ascii.eqb Bool.eqb]; reflexivity);
      cbn [GoEffects.on_normal] ].
  ct_seq_twp.
  eapply twp_hif_single; [ct_eval |].
  destruct sVal; cbn [Bool.eqb].
  - apply twp_hskip_single.
    cbn [GoEffects.on_normal].
    ct_seq_twp.
    eapply twp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | ct_eval
      | intro g4; cbn [SliceOps.eval]; unfold SliceOps.vint;
        erewrite assign_results_one by ct_assign_flat;
        cbn [GoEffects.on_normal] ].
    ct_seq_twp.
    eapply twp_hassign_single;
      [ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]].
    ct_seq_twp.
    eapply twp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | ct_eval
      | intro g5; cbn [SliceOps.eval]; unfold SliceOps.vint;
        erewrite assign_results_one by ct_assign_flat;
        cbn [GoEffects.on_normal] ].
    ct_seq_twp.
    eapply twp_hassign_single;
      [ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]].
    ct_seq_twp.
    eapply twp_hassign_single;
      [ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]].
    ct_seq_twp.
    eapply twp_hif_single; [ct_eval |].
    destruct (Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownC)) <?
              Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownI)))%Z eqn:Hmin;
      rh_bool_full.
    all: lazymatch goal with
      | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HAssign _ _) _ _ _ _ =>
          eapply twp_hassign_single;
          [ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]]
      | |- GoEffectsTotal.twp _ _ _ _ _ _ _ E.HSkip _ _ _ _ =>
          apply twp_hskip_single; cbn [GoEffects.on_normal]
      end.
    all: repeat lazymatch goal with
      | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
          apply twp_hseq_assoc
      | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HAssign _ _) _) _ _ _ _ =>
          apply twp_hseq_step;
          eapply twp_hassign_single;
          [ct_eval | ct_assign_flat | cbn [GoEffects.on_normal]]
      end.
    all: ct_seq_twp;
         eapply twp_hfor_single;
           [ exact (check_tree_loop0_tinv_eq initEnv)
           | exact (check_tree_loop0_meas_eq initEnv)
           | |].
    + exists h, ownI, ownSec, ownC, (Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownC))), 0.
      rewrite HvseqEq; ct_close_inv0.
    + ct_step_loop0_twp.
    + exists h, ownI, ownSec, ownC, (Z.of_nat (SliceOps.len (SliceOps.hdr_raw ownI))), 0.
      rewrite HvseqEq; ct_close_inv0.
    + ct_step_loop0_twp.
  - eapply twp_hreturn_single; [ct_eval | exact I].
Qed.

(**
  [checkTreeOwnedCompleteness_bfs_soundness] connects the cursor-equals-count owned
  completeness check verified for [checkTreeOwnedCompleteness] to
  [GraphVerify.bfs_owned_completeness]: when the contiguous BFS child cursor reaches
  [total], every node is either an external root or claimed by a parent.

  Takes [total] ([nat]) which is the total number of tree nodes.
  Takes [externalCount] ([nat]) which is the number of external roots.
  Takes [claimStart] ([nat -> nat]) which maps each parent to its first child.
  Takes [claimEnd] ([nat -> nat]) which maps each parent to its end cursor.
*)
Lemma checkTreeOwnedCompleteness_bfs_soundness
    (total externalCount : nat)
    (claimStart claimEnd : nat -> nat) :
  bfs_cursor_valid total externalCount claimStart claimEnd ->
  claimStart 0%nat = externalCount ->
  (forall parent, (S parent < total)%nat -> claimStart (S parent) = claimEnd parent) ->
  (total > 0)%nat ->
  (claimEnd (total - 1)%nat = total <->
   forall vertex,
     (vertex < total)%nat ->
     (vertex < externalCount)%nat \/
     exists parent, bfs_child total claimStart claimEnd parent vertex).
Proof.
  exact (bfs_owned_completeness total externalCount claimStart claimEnd).
Qed.

(**
  [checkTreeOwnedCompleteness_contract] establishes the full contract for
  [wire.checkTreeOwnedCompleteness], including panic-freedom and termination.
*)
Theorem checkTreeOwnedCompleteness_contract : subject_goal.
Proof.
  destruct check_tree_all as (Hholds & Hnopanic & _).
  split; [| split; [| split]].
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj2 (Hholds args heap results finalHeap Hpre Hrun)).
  - exact Hnopanic.
  - exact check_tree_term.
Qed.

(**
  [checkTreeOwnedCompleteness_contract_nostuck] establishes progress for
  [wire.checkTreeOwnedCompleteness].
*)
Theorem checkTreeOwnedCompleteness_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 check_tree_all)).
Qed.
