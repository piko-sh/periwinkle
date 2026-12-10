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
From Proofs.proofs.lib Require Import EntryHeapAll WireStep.
From RH.Subjects.proofs.wire.AllZero Require Import
  AllZero_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [all_zero_pre] captures the byte-slice registration required by [AllZero].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the inspected byte slice.
*)
Local Definition all_zero_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  Sem.slice_reg heap args "data" /\
  RecordValues.slice_register heap args "data" /\
  Sem.slice_in heap args "data" 0 256.

(**
  [all_zero_post] states that [AllZero] returns [true] for empty slices and returns
  [true] if and only if every byte of [data] is zero.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the boolean result.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition all_zero_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  ((RSE.length (Sem.hseq heap args "data") = 0)%Z ->
   Sem.result_bool results = true) /\
  (Sem.result_bool results = true <->
   (forall index : Z,
      (0 <= index < RSE.length (Sem.hseq heap args "data"))%Z ->
      (RSE.index (Sem.hseq heap args "data") index = 0)%Z)).

(**
  [decode_le64_zero_iff] proves that a little-endian 64-bit word assembled from eight
  byte values in [[0, 256)) equals zero if and only if every one of the eight bytes
  equals zero.

  Takes [byte0] ([Z]) through [byte7] ([Z]) which are the eight bytes.
*)
Local Lemma decode_le64_zero_iff
    (byte0 byte1 byte2 byte3 byte4 byte5 byte6 byte7 : Z) :
  0 <= byte0 < 256 ->
  0 <= byte1 < 256 ->
  0 <= byte2 < 256 ->
  0 <= byte3 < 256 ->
  0 <= byte4 < 256 ->
  0 <= byte5 < 256 ->
  0 <= byte6 < 256 ->
  0 <= byte7 < 256 ->
  (SliceOps.decode_le SliceOps.EW64
     [byte0; byte1; byte2;
      byte3; byte4; byte5;
      byte6; byte7] = 0 <->
   byte0 = 0 /\ byte1 = 0 /\ byte2 = 0 /\ byte3 = 0 /\
   byte4 = 0 /\ byte5 = 0 /\ byte6 = 0 /\ byte7 = 0).
Proof.
  intros Hbyte0 Hbyte1 Hbyte2 Hbyte3 Hbyte4 Hbyte5 Hbyte6 Hbyte7.
  unfold SliceOps.decode_le.
  rewrite !Z.mod_small by lia.
  lia.
Qed.

(**
  [data_view_spec] abstracts the owned [data] slice in [AllZero], covering both non-nil
  and nil byte slices uniformly.

  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
  Takes [ownedVal] ([Memory.mem_value]) which is the owned slice value.
  Takes [sliceLen] ([nat]) which is the slice length.
*)
Local Definition data_view_spec
    (initEnv : E.env)
    (initHeap : Memory.heap)
    (ownHeap : Memory.heap)
    (ownedVal : Memory.mem_value)
    (sliceLen : nat) : Prop :=
  Z.of_nat sliceLen = RSE.length (Sem.hseq initHeap initEnv "data") /\
  Z.of_nat sliceLen < Core.int64_half /\
  Memory.typed Memory.Interface ownedVal = true /\
  exists block off cap,
    ownedVal = SliceOps.value_of (SliceOps.Hdr (Some block) off sliceLen cap) /\
    (off + cap <= List.length (SliceOps.contents ownHeap (Some block)))%nat /\
    (sliceLen <= cap)%nat /\
    Z.of_nat cap < Core.int64_half /\
    SliceOps.ints_ok (SliceOps.contents ownHeap (Some block)) /\
    SliceOps.elems_in 0 256 (SliceOps.contents ownHeap (Some block)) /\
    forall index : Z,
      0 <= index < Z.of_nat sliceLen ->
      RSE.index (Sem.hseq initHeap initEnv "data") index =
      nth (off + Z.to_nat index) (SliceOps.contents ownHeap (Some block)) 0.

(**
  [all_zero_inv0] is the loop invariant for the 8-byte word scan loop of [AllZero].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
  Takes [env] ([E.env]) which is the current loop-head environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Definition all_zero_inv0
    (initEnv : E.env)
    (initHeap : Memory.heap)
    (env : E.env)
    (heap : Memory.heap) : Prop :=
  exists ownedVal sliceLen offset,
    H.lookup "data" env = Some ownedVal /\
    H.lookup "offset" env = Some (Memory.Leaf (Core.VInt offset)) /\
    0 <= offset <= Z.of_nat sliceLen /\
    data_view_spec initEnv initHeap heap ownedVal sliceLen /\
    (forall index : Z,
       0 <= index < offset ->
       RSE.index (Sem.hseq initHeap initEnv "data") index = 0) /\
    (exists v0, H.lookup "#t0" env = Some (Memory.Leaf (Core.VInt v0))) /\
    (exists v1, H.lookup "#t1" env = Some v1 /\ Memory.typed Memory.Interface v1 = true) /\
    (exists v2,
       H.lookup "#t2" env = Some (Memory.WordValue (Words.Word Words.Uint64 v2)) /\
       Words.validb Words.Uint64 v2 = true) /\
    (exists v3, H.lookup "#t3" env = Some (Memory.Leaf (Core.VBool v3))) /\
    H.lookup "#t4" env = None /\
    H.lookup "#t5" env = None.

(**
  [all_zero_inv1] is the loop invariant for the trailing single-byte scan loop of
  [AllZero].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
  Takes [env] ([E.env]) which is the current loop-head environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Definition all_zero_inv1
    (initEnv : E.env)
    (initHeap : Memory.heap)
    (env : E.env)
    (heap : Memory.heap) : Prop :=
  exists ownedVal sliceLen offset,
    H.lookup "data" env = Some ownedVal /\
    H.lookup "offset" env = Some (Memory.Leaf (Core.VInt offset)) /\
    0 <= offset <= Z.of_nat sliceLen /\
    data_view_spec initEnv initHeap heap ownedVal sliceLen /\
    (forall index : Z,
       0 <= index < offset ->
       RSE.index (Sem.hseq initHeap initEnv "data") index = 0) /\
    (exists v4, H.lookup "#t4" env = Some (Memory.Leaf (Core.VInt v4))) /\
    (exists v5, H.lookup "#t5" env = Some (Memory.Leaf (Core.VInt v5))).

(**
  [all_zero_invs] attaches [all_zero_inv0] and [all_zero_inv1] to loops 0 and 1 of
  [AllZero].

  Takes [fnName] ([string]) which identifies the function.
  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
*)
Local Definition all_zero_invs
    (fnName : string)
    (initEnv : E.env)
    (initHeap : Memory.heap) : Sem.invariants :=
  if String.eqb fnName "AllZero" then
    [ (Sem.loop_of body "AllZero" 0, all_zero_inv0 initEnv initHeap);
      (Sem.loop_of body "AllZero" 1, all_zero_inv1 initEnv initHeap) ]
  else
    [].

(**
  [all_zero_tinvs] existentially abstracts the entry heap in [all_zero_inv0] and
  [all_zero_inv1] for termination verification.

  Takes [fnName] ([string]) which identifies the function.
  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Definition all_zero_tinvs
    (fnName : string)
    (initEnv : E.env) : GoEffects.invariants :=
  if String.eqb fnName "AllZero" then
    [ (Sem.loop_of body "AllZero" 0,
       fun env heap => exists initHeap, all_zero_inv0 initEnv initHeap env heap);
      (Sem.loop_of body "AllZero" 1,
       fun env heap => exists initHeap, all_zero_inv1 initEnv initHeap env heap) ]
  else
    [].

(**
  [all_zero_meas] supplies decreasing termination measures [len(data) - offset] for both
  loops of [AllZero].

  Takes [fnName] ([string]) which identifies the function.
  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Definition all_zero_meas
    (fnName : string)
    (initEnv : E.env) : GoEffectsTotal.measures :=
  if String.eqb fnName "AllZero" then
    [ (Sem.loop_of body "AllZero" 0,
       fun env _ =>
         match H.lookup "data" env with
         | Some val => Z.of_nat (SliceOps.len (SliceOps.hdr_raw val))
         | None => 0
         end - Sem.local_int env "offset");
      (Sem.loop_of body "AllZero" 1,
       fun env _ =>
         match H.lookup "data" env with
         | Some val => Z.of_nat (SliceOps.len (SliceOps.hdr_raw val))
         | None => 0
         end - Sem.local_int env "offset") ]
  else
    [].

(**
  [all_zero_ranks] assigns a constant call-graph rank to [AllZero].

  Takes [fnName] ([string]) which identifies the function.
*)
Local Definition all_zero_ranks (fnName : string) : GoEffectsTotal.rank :=
  if String.eqb fnName "AllZero" then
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
  [assign_iface_existing] writes a valid interface value into an existing interface
  local slot.

  Takes [name] ([string]) which is the local variable name.
  Takes [newVal] ([Memory.mem_value]) which is the new interface value.
  Takes [env] ([E.env]) which is the environment.
*)
Local Lemma assign_iface_existing
    (name : string)
    (newVal : Memory.mem_value)
    (env : E.env) :
  (exists oldVal,
     H.lookup name env = Some oldVal /\ Memory.typed Memory.Interface oldVal = true) ->
  Memory.typed Memory.Interface newVal = true ->
  StringOps4.assign_local name newVal env = Some (H.update name newVal env).
Proof.
  intros [oldVal [Hlu HoldTy]] HnewTy.
  unfold StringOps4.assign_local.
  rewrite Hlu.
  rewrite (same_shape_interface oldVal newVal HoldTy HnewTy).
  reflexivity.
Qed.

(**
  [assign_u64_existing] writes a valid [uint64] word into an existing [uint64] local
  slot.

  Takes [name] ([string]) which is the local variable name.
  Takes [newVal] ([Z]) which is the new unsigned 64-bit value.
  Takes [env] ([E.env]) which is the environment.
*)
Local Lemma assign_u64_existing
    (name : string)
    (newVal : Z)
    (env : E.env) :
  (exists oldVal,
     H.lookup name env = Some (Memory.WordValue (Words.Word Words.Uint64 oldVal)) /\
     Words.validb Words.Uint64 oldVal = true) ->
  Words.validb Words.Uint64 newVal = true ->
  StringOps4.assign_local name (Memory.WordValue (Words.Word Words.Uint64 newVal)) env =
  Some (H.update name (Memory.WordValue (Words.Word Words.Uint64 newVal)) env).
Proof.
  intros [oldVal [Hlu HoldValid]] HnewValid.
  unfold StringOps4.assign_local.
  rewrite Hlu.
  unfold StringOps4.H.same_shape, Words.value_validb.
  cbn.
  rewrite HoldValid, HnewValid.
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
  [assign_fresh_local] writes any value into a fresh local slot.

  Takes [name] ([string]) which is the local variable name.
  Takes [val] ([Memory.mem_value]) which is the stored value.
  Takes [env] ([E.env]) which is the environment.
*)
Local Lemma assign_fresh_local
    (name : string)
    (val : Memory.mem_value)
    (env : E.env) :
  H.lookup name env = None ->
  StringOps4.assign_local name val env = Some (H.update name val env).
Proof.
  intros Hlu.
  unfold StringOps4.assign_local.
  rewrite Hlu.
  reflexivity.
Qed.

(**
  [wp_hfor_single] unfolds a single [E.HFor] statement in [GoEffectsExt.wp] by supplying
  the loop invariant lookup directly.

  Takes [prog] ([E.program]) through [heap] ([Memory.heap]) which are the
  [GoEffectsExt.wp] parameters, and [inv] which is the resolved invariant.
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
  [wp_hbreak_single] discharges an [E.HBreak] statement in [GoEffectsExt.wp].

  Takes [prog] ([E.program]) through [heap] ([Memory.heap]) which are the
  [GoEffectsExt.wp] parameters.
*)
Local Lemma wp_hbreak_single
    (prog : E.program)
    (specs : string -> GoEffects.spec)
    (allowPanic : Prop)
    (strict : bool)
    (level : nat)
    (invs : GoEffects.invariants)
    (Q : GoEffects.posts)
    (R : GoEffects.result -> Memory.heap -> Prop)
    (env : E.env)
    (heap : Memory.heap) :
  GoEffects.on_break Q env heap ->
  GoEffectsExt.wp prog specs allowPanic strict level invs E.HBreak Q R env heap.
Proof.
  intros Hbrk.
  exact Hbrk.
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
  [twp_hfor_single] unfolds a single [E.HFor] statement in [GoEffectsTotal.twp] using
  resolved invariant and measure functions.

  Takes [prog] ([E.program]) through [heap] ([Memory.heap]) which are the
  [GoEffectsTotal.twp] parameters, plus [inv] and [measure].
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
         0 <= measure env' heap' /\
         GoEffectsTotal.twp prog specs ranks level cur invs meas loopBody
           (GoEffects.Posts
              (GoEffectsTotal.twp prog specs ranks level cur invs meas post
                 (GoEffects.Posts
                    (fun env2 heap2 =>
                       inv env2 heap2 /\ measure env2 heap2 < measure env' heap')
                    (GoEffects.on_normal Q)
                    (fun _ _ => False))
                 R)
              (GoEffects.on_normal Q)
              (GoEffectsTotal.twp prog specs ranks level cur invs meas post
                 (GoEffects.Posts
                    (fun env2 heap2 =>
                       inv env2 heap2 /\ measure env2 heap2 < measure env' heap')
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
  intros Hlu Hm Hinit Hstep.
  cbn [GoEffectsTotal.twp].
  rewrite Hlu, Hm.
  split; [exact Hinit | exact Hstep].
Qed.

(**
  [twp_hassign_single] steps a single [E.HAssign] statement in [GoEffectsTotal.twp].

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
  E.eval_expr prog rhs env = Some val ->
  StringOps4.assign_local name val env = Some nextEnv ->
  GoEffects.on_normal Q nextEnv heap ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HAssign name rhs) Q R env heap.
Proof.
  intros Heval Hassign Hnext.
  cbn [GoEffectsTotal.twp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, StringOps4.heap_execute,
         StringOps4.write_register, E.lower_expr, GoEffectsTotal.top_level.
  cbn [Nat.leb].
  rewrite Heval.
  cbn [H.eval_expr].
  rewrite Hassign.
  exact Hnext.
Qed.

(**
  [twp_hnumeric_single] steps a single [E.HNumeric] statement in [GoEffectsTotal.twp].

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
  [twp_hif_single] steps a single [E.HIf] statement in [GoEffectsTotal.twp].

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
         match GoEffectsExt.w_results GoEffectsTotal.top_level names results env with
         | Some nextEnv => GoEffects.on_normal Q nextEnv nextHeap
         | None => True
         end
     | SliceOps.Panic _ => True
     | SliceOps.Ill => True
     end) ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas
    (E.HCall names fnId argExprs) Q R env heap.
Proof.
  intros Hcall Heval Hstep.
  cbn [GoEffectsTotal.twp].
  rewrite Hcall, Heval.
  exact Hstep.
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
  [twp_hbreak_single] discharges [E.HBreak] in [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) through [heap] ([Memory.heap]) which are the
  [GoEffectsTotal.twp] parameters.
*)
Local Lemma twp_hbreak_single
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
  GoEffects.on_break Q env heap ->
  GoEffectsTotal.twp prog specs ranks level cur invs meas E.HBreak Q R env heap.
Proof.
  exact (fun H => H).
Qed.

(**
  [twp_hreturn_single] discharges [E.HReturn] in [GoEffectsTotal.twp] when the return
  postcondition is trivial.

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
  [az_lookup] simplifies nested [H.lookup]/[H.update] chains in the goal.
*)
Local Ltac az_lookup :=
  repeat match goal with
  | |- context [H.lookup ?x (H.update ?y ?v ?e)] =>
      first
      [ rewrite (lookup_update_same x v e)
      | rewrite (lookup_update_other x y v e) by (vm_compute; reflexivity) ]
  end;
  cbn [H.lookup String.eqb Ascii.eqb Bool.eqb].

(**
  [az_eval_in_inv] evaluates side-effect-free expressions and validity predicates using
  bindings from the [AllZero] loop invariant.
*)
Local Ltac az_eval_in_inv :=
  unfold E.lower_expr;
  cbn [E.eval_values E.eval_expr H.eval_expr Core.eval_bin
       Words.typed Words.value_eqb Words.kind_eqb
       Words.value_kind Words.value_integer Words.of_Z option_map];
  az_lookup;
  repeat match goal with
  | H : H.lookup ?k ?e = Some ?v |- context [H.lookup ?k ?e] => rewrite H
  end;
  cbn [E.eval_values E.eval_expr H.eval_expr Core.eval_bin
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
  [az_assign_in_inv] discharges integer, boolean, interface, uint64, or fresh local
  assignments using bindings from the [AllZero] loop invariant.
*)
Local Ltac az_assign_in_inv :=
  first
  [ apply assign_int_existing;
    first
    [ assumption
    | match goal with
      | H : exists v, H.lookup ?k ?e = Some (Memory.Leaf (Core.VInt v)) |-
          exists _, H.lookup ?k _ = _ =>
          let vv := fresh "v" in
          let Hlu := fresh "Hlu" in
          destruct H as [vv Hlu]; exists vv; az_lookup; exact Hlu
      end
    | eexists; az_lookup; try eassumption; reflexivity ]
  | apply assign_bool_existing;
    first
    [ assumption
    | match goal with
      | H : exists v, H.lookup ?k ?e = Some (Memory.Leaf (Core.VBool v)) |-
          exists _, H.lookup ?k _ = _ =>
          let vv := fresh "v" in
          let Hlu := fresh "Hlu" in
          destruct H as [vv Hlu]; exists vv; az_lookup; exact Hlu
      end
    | eexists; az_lookup; try eassumption; reflexivity ]
  | apply assign_iface_existing;
    [ first
      [ assumption
      | match goal with
        | H : exists v, H.lookup ?k ?e = Some v /\ Memory.typed Memory.Interface v = true |-
            exists _, H.lookup ?k _ = _ /\ _ =>
            let vv := fresh "v" in
            let Hlu := fresh "Hlu" in
            let Hty := fresh "Hty" in
            destruct H as [vv [Hlu Hty]];
            exists vv;
            split; [az_lookup; exact Hlu | exact Hty]
        end
      | eexists;
        split;
        [ az_lookup; try eassumption; reflexivity
        | first [eassumption | apply SliceOps.value_of_typed | reflexivity] ] ]
    | first [eassumption | apply SliceOps.value_of_typed | reflexivity] ]
  | apply assign_u64_existing;
    [ first
      [ assumption
      | match goal with
        | H : exists v,
            H.lookup ?k ?e = Some (Memory.WordValue (Words.Word Words.Uint64 v)) /\ _ |-
            exists _, H.lookup ?k _ = _ /\ _ =>
            let vv := fresh "v" in
            let Hlu := fresh "Hlu" in
            let Hval := fresh "Hval" in
            destruct H as [vv [Hlu Hval]];
            exists vv;
            split; [az_lookup; exact Hlu | exact Hval]
        end
      | eexists;
        split;
        [ az_lookup; try eassumption; reflexivity
        | first [eassumption | vm_compute; reflexivity] ] ]
    | first [eassumption | rh_valid_close] ]
  | apply assign_fresh_local;
    az_lookup;
    try eassumption;
    reflexivity
  | rh_step_assign_local ].

(**
  [all_zero_loop0_inv_eq] confirms that looking up loop 0 in [all_zero_invs] returns
  [all_zero_inv0].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
*)
Local Lemma all_zero_loop0_inv_eq (initEnv : E.env) (initHeap : Memory.heap) :
  GoEffects.inv_lookup (all_zero_invs "AllZero" initEnv initHeap)
    (Sem.loop_of body "AllZero" 0) =
  all_zero_inv0 initEnv initHeap.
Proof.
  unfold all_zero_invs.
  cbn [String.eqb Ascii.eqb Bool.eqb GoEffects.inv_lookup].
  replace (GoEffects.stmt_eqb (Sem.loop_of body "AllZero" 0)
             (Sem.loop_of body "AllZero" 0))
    with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(**
  [all_zero_loop1_inv_eq] confirms that looking up loop 1 in [all_zero_invs] returns
  [all_zero_inv1].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
*)
Local Lemma all_zero_loop1_inv_eq (initEnv : E.env) (initHeap : Memory.heap) :
  GoEffects.inv_lookup (all_zero_invs "AllZero" initEnv initHeap)
    (Sem.loop_of body "AllZero" 1) =
  all_zero_inv1 initEnv initHeap.
Proof.
  unfold all_zero_invs.
  cbn [String.eqb Ascii.eqb Bool.eqb GoEffects.inv_lookup].
  replace (GoEffects.stmt_eqb (Sem.loop_of body "AllZero" 0)
             (Sem.loop_of body "AllZero" 1))
    with false by (vm_compute; reflexivity).
  replace (GoEffects.stmt_eqb (Sem.loop_of body "AllZero" 1)
             (Sem.loop_of body "AllZero" 1))
    with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(**
  [all_zero_loop0_tinv_eq] confirms that looking up loop 0 in [all_zero_tinvs] returns
  the existential form of [all_zero_inv0].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Lemma all_zero_loop0_tinv_eq (initEnv : E.env) :
  GoEffects.inv_lookup (all_zero_tinvs "AllZero" initEnv)
    (Sem.loop_of body "AllZero" 0) =
  (fun env heap => exists initHeap, all_zero_inv0 initEnv initHeap env heap).
Proof.
  unfold all_zero_tinvs.
  cbn [String.eqb Ascii.eqb Bool.eqb GoEffects.inv_lookup].
  replace (GoEffects.stmt_eqb (Sem.loop_of body "AllZero" 0)
             (Sem.loop_of body "AllZero" 0))
    with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(**
  [all_zero_loop1_tinv_eq] confirms that looking up loop 1 in [all_zero_tinvs] returns
  the existential form of [all_zero_inv1].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Lemma all_zero_loop1_tinv_eq (initEnv : E.env) :
  GoEffects.inv_lookup (all_zero_tinvs "AllZero" initEnv)
    (Sem.loop_of body "AllZero" 1) =
  (fun env heap => exists initHeap, all_zero_inv1 initEnv initHeap env heap).
Proof.
  unfold all_zero_tinvs.
  cbn [String.eqb Ascii.eqb Bool.eqb GoEffects.inv_lookup].
  replace (GoEffects.stmt_eqb (Sem.loop_of body "AllZero" 0)
             (Sem.loop_of body "AllZero" 1))
    with false by (vm_compute; reflexivity).
  replace (GoEffects.stmt_eqb (Sem.loop_of body "AllZero" 1)
             (Sem.loop_of body "AllZero" 1))
    with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(**
  [all_zero_loop0_meas_eq] confirms that looking up loop 0 in [all_zero_meas] returns
  the decreasing measure [len(data) - offset].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Lemma all_zero_loop0_meas_eq (initEnv : E.env) :
  GoEffectsTotal.meas_lookup (all_zero_meas "AllZero" initEnv)
    (Sem.loop_of body "AllZero" 0) =
  (fun env _ =>
     match H.lookup "data" env with
     | Some val => Z.of_nat (SliceOps.len (SliceOps.hdr_raw val))
     | None => 0
     end - Sem.local_int env "offset").
Proof.
  unfold all_zero_meas.
  cbn [String.eqb Ascii.eqb Bool.eqb GoEffectsTotal.meas_lookup].
  replace (GoEffects.stmt_eqb (Sem.loop_of body "AllZero" 0)
             (Sem.loop_of body "AllZero" 0))
    with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(**
  [all_zero_loop1_meas_eq] confirms that looking up loop 1 in [all_zero_meas] returns
  the decreasing measure [len(data) - offset].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
*)
Local Lemma all_zero_loop1_meas_eq (initEnv : E.env) :
  GoEffectsTotal.meas_lookup (all_zero_meas "AllZero" initEnv)
    (Sem.loop_of body "AllZero" 1) =
  (fun env _ =>
     match H.lookup "data" env with
     | Some val => Z.of_nat (SliceOps.len (SliceOps.hdr_raw val))
     | None => 0
     end - Sem.local_int env "offset").
Proof.
  unfold all_zero_meas.
  cbn [String.eqb Ascii.eqb Bool.eqb GoEffectsTotal.meas_lookup].
  replace (GoEffects.stmt_eqb (Sem.loop_of body "AllZero" 0)
             (Sem.loop_of body "AllZero" 1))
    with false by (vm_compute; reflexivity).
  replace (GoEffects.stmt_eqb (Sem.loop_of body "AllZero" 1)
             (Sem.loop_of body "AllZero" 1))
    with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(**
  [all_zero_data_view_entry] constructs [data_view_spec] from the entry slice
  registration hypotheses for [AllZero].

  Takes [initEnv] ([E.env]) which holds the entry arguments.
  Takes [initHeap] ([Memory.heap]) which is the entry memory heap.
  Takes [rawVal] ([Memory.mem_value]) which is the raw [data] argument.
*)
Local Lemma all_zero_data_view_entry
    (initEnv : E.env)
    (initHeap : Memory.heap)
    (rawVal : Memory.mem_value) :
  H.lookup "data" initEnv = Some rawVal ->
  Memory.typed Memory.Interface rawVal = true ->
  Sem.slice_reg initHeap initEnv "data" ->
  Sem.slice_in initHeap initEnv "data" 0 256 ->
  exists ownedVal ownHeap sliceLen,
    (forall growth, SliceOps.eval growth SliceOps.Own [rawVal] initHeap =
                    SliceOps.Values [ownedVal] ownHeap) /\
    data_view_spec initEnv initHeap ownHeap ownedVal sliceLen.
Proof.
  intros Hlu Hty Hreg Hin.
  destruct (rh_entry_slice_reg_inv initHeap initEnv "data" rawVal Hlu Hreg)
    as [(block & off & len & cap & Hhdr & Hcap & Hints & Hle & Hlt) | [Hhdr ->]].
  - exists (SliceOps.value_of (SliceOps.Hdr (Some block) off len cap)), initHeap, len.
    split.
    + intro growth.
      cbn [SliceOps.eval].
      rewrite Hhdr.
      reflexivity.
    + unfold data_view_spec.
      unfold Sem.slice_in, GoSlices.slice_in, SliceOps.hin in Hin.
      rewrite Hlu, Hhdr in Hin.
      split.
      * unfold Sem.hseq, GoSlices.hseq.
        rewrite Hlu.
        symmetry.
        exact (hseq_length_hdr initHeap rawVal block off len cap Hhdr Hcap Hle).
      * split; [lia |].
        split; [apply SliceOps.value_of_typed |].
        exists block, off, cap.
        repeat split; try assumption; try reflexivity; try lia.
        intros index Hidx.
        unfold Sem.hseq, GoSlices.hseq.
        rewrite Hlu.
        exact (hseq_index_hdr initHeap rawVal block off len cap index Hhdr Hcap Hle Hidx).
  - exists (SliceOps.value_of (SliceOps.Hdr (Some (List.length initHeap)) 0 0 0)),
           (initHeap ++ [SliceOps.block []])%list, 0%nat.
    split.
    + intro growth.
      reflexivity.
    + unfold data_view_spec.
      split.
      * unfold Sem.hseq, GoSlices.hseq.
        rewrite Hlu.
        symmetry.
        apply hseq_length_nil.
      * split; [unfold Core.int64_half; lia |].
        split; [apply SliceOps.value_of_typed |].
        exists (List.length initHeap), 0%nat, 0%nat.
        assert (HnilContents :
                  SliceOps.contents (initHeap ++ [SliceOps.block []])%list
                    (Some (List.length initHeap)) = []).
        { unfold SliceOps.contents.
          rewrite nth_error_app_last.
          reflexivity. }
        repeat split;
          try reflexivity;
          try (rewrite HnilContents; unfold SliceOps.ints_ok, SliceOps.elems_in; constructor);
          try (unfold Core.int64_half; lia).
Qed.

(**
  [all_zero_all] discharges contract correctness, panic-freedom, and progress for
  [AllZero] in a single [EntryHeap] pass.
*)
Local Lemma all_zero_all :
  EntryHeap.holds body all_zero_pre all_zero_post /\
  EntryHeap.never_panics body all_zero_pre /\
  EntryHeap.never_stuck body all_zero_pre.
Proof.
  eapply (entry_all_of_vc body all_zero_pre all_zero_post rh_specs all_zero_invs).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre all_zero_pre.
    match goal with
    | Hlu : H.lookup "data" a = Some ?rawVal,
      Hty : Memory.typed Memory.Interface ?rawVal = true,
      Hreg : GoSlices.slice_reg h a "data",
      Hin : GoSlices.slice_in h a "data" 0 256 |- _ =>
        assert (Hreg0 : Sem.slice_reg h [("data", rawVal)] "data")
          by (unfold Sem.slice_reg, GoSlices.slice_reg in *;
              cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
              rewrite Hlu in Hreg; exact Hreg);
        assert (Hin0_entry : Sem.slice_in h [("data", rawVal)] "data" 0 256)
          by (unfold Sem.slice_in, GoSlices.slice_in in *;
              cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
              rewrite Hlu in Hin; exact Hin);
        assert (HseqEq : Sem.hseq h [("data", rawVal)] "data" = Sem.hseq h a "data")
          by (unfold Sem.hseq, GoSlices.hseq;
              cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
              rewrite Hlu; reflexivity);
        destruct (all_zero_data_view_entry [("data", rawVal)] h rawVal
                    eq_refl Hty Hreg0 Hin0_entry)
          as (ownedVal & ownHeap & sliceLen & HownEval & Hview)
    end.
    apply wp_hseq_step.
    eapply wp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | rh_step_eval
      | intro growth;
        rewrite HownEval;
        destruct Hview as (HlenEq & HlenLt & HownTy & Hcases);
        erewrite assign_results_one by
          (unfold StringOps4.assign_local; cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
           rewrite (same_shape_interface _ _ Hty HownTy); reflexivity);
        cbn [GoEffects.on_normal] ].
    repeat rh_step_one.
    eapply wp_hfor_single; [exact (all_zero_loop0_inv_eq [("data", arg)] h) | |].
    + exists ownedVal, sliceLen, 0.
      split; [az_lookup; reflexivity |].
      split; [az_lookup; reflexivity |].
      split; [lia |].
      split; [unfold data_view_spec; repeat split; try assumption |].
      split; [intros ? ?; lia |].
      split; [exists 0; az_lookup; reflexivity |].
      split;
        [ exists (Memory.InterfaceValue None);
          split; [az_lookup; reflexivity | reflexivity]
        |].
      split;
        [ exists 0;
          split; [az_lookup; reflexivity | vm_compute; reflexivity]
        |].
      split; [exists false; az_lookup; reflexivity |].
      split; [az_lookup; reflexivity | az_lookup; reflexivity].
    + intros env0 h0 (ov0 & slen0 & off0 & Hdata0 & Hoff0 & HoffB0 & Hview0 &
                      Hpref0 & Ht0_0 & Ht1_0 & Ht2_0 & Ht3_0 & Ht4_0 & Ht5_0) _.
      cbn [E.eval_expr H.eval_expr].
      destruct Hview0 as (HlenEq0 & HlenLt0 & HovTy0 & b0 & o0 & c0 & -> &
                          Hcap0 & Hle0 & Hlt0 & Hints0 & Hin0 & Hidx0).
      apply wp_hseq_step.
      eapply wp_hcall_slice_single;
        [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
        | az_eval_in_inv
        | intro growth0;
          cbn [SliceOps.eval SliceOps.hdr_raw SliceOps.len];
          change (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)))
            with (SliceOps.Hdr (Some b0) o0 slen0 c0);
          cbn [SliceOps.len];
          erewrite assign_results_one by
            (unfold SliceOps.vint;
             try rewrite Core.normalize64_identity
               by (unfold Core.signed64, Core.int64_half in *; lia);
             az_assign_in_inv);
          cbn [GoEffects.on_normal] ].
      eapply wp_hif_single; [az_eval_in_inv |].
      rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half in *; lia).
      destruct (off0 <=? Z.of_nat slen0 - 8)%Z eqn:Hmore8; rh_bool_full.
      * repeat lazymatch goal with
          | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
              apply GoEffectsExt.wp_hseq_assoc_ext
          end.
        apply wp_hseq_step.
        eapply wp_hcall_slice_single;
          [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
          | az_eval_in_inv
          | intro growth1;
            cbn [SliceOps.eval SliceOps.reslice SliceOps.hdr_raw SliceOps.off
                 SliceOps.len SliceOps.cap SliceOps.blk];
            change (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)))
              with (SliceOps.Hdr (Some b0) o0 slen0 c0);
            cbn [SliceOps.off SliceOps.len SliceOps.cap SliceOps.blk];
            rewrite Core.normalize64_identity
              by (unfold Core.signed64, Core.int64_half in *; lia);
            replace ((0 <=? off0) && (off0 <=? off0 + 8) && (off0 + 8 <=? Z.of_nat c0))%bool
              with true by (rh_bool_full; lia);
            cbv zeta iota;
            erewrite assign_results_one by az_assign_in_inv;
            cbn [GoEffects.on_normal] ].
        apply wp_hseq_step.
        eapply wp_hcall_slice_single;
          [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
          | az_eval_in_inv
          | intro growth2;
            cbn [SliceOps.eval SliceOps.endian_size SliceOps.endian_word_kind
                 SliceOps.reslice SliceOps.hdr_raw SliceOps.off
                 SliceOps.len SliceOps.cap SliceOps.blk];
            unfold SliceOps.reslice;
            cbn [SliceOps.off SliceOps.len SliceOps.cap SliceOps.blk];
            change (SliceOps.hdr_raw
                      (SliceOps.value_of
                         (SliceOps.Hdr (Some b0) (o0 + Z.to_nat off0)
                            (Z.to_nat (off0 + 8) - Z.to_nat off0) (c0 - Z.to_nat off0))))
              with (SliceOps.Hdr (Some b0) (o0 + Z.to_nat off0)
                      (Z.to_nat (off0 + 8) - Z.to_nat off0) (c0 - Z.to_nat off0));
            cbn [SliceOps.off SliceOps.len SliceOps.cap SliceOps.blk];
            replace (8 <=? Z.to_nat (off0 + 8) - Z.to_nat off0)%nat
              with true by (symmetry; apply Nat.leb_le; lia);
            cbv zeta iota;
            unfold SliceOps.decode_endian;
            match goal with
            | |- context [SliceOps.decode_le SliceOps.EW64 ?bs] =>
                set (wordVal := SliceOps.decode_le SliceOps.EW64 bs)
            end;
            assert (HwordBounds : 0 <= wordVal < 18446744073709551616)
              by apply decode_le64_bounds;
            unfold Words.of_Z;
            rewrite rh_normalize_uint64_id by lia;
            erewrite assign_results_one;
            [ cbn [GoEffects.on_normal]
            | apply assign_u64_existing;
              [ destruct Ht2_0 as [v2 [Hv2 Hval2]];
                exists v2;
                split; [az_lookup; exact Hv2 | exact Hval2]
              | apply Words.validb_true_iff;
                unfold Words.in_range;
                change (Words.lower_bound Words.Uint64) with 0;
                change (Words.upper_bound Words.Uint64) with 18446744073709551616;
                lia ] ] ].
        apply wp_hseq_step.
        eapply wp_hnumeric_single;
          [ az_eval_in_inv
          | rh_step_numeric_eval
          | unfold H.assign_local;
            destruct Ht3_0 as [v3 Hv3];
            az_lookup;
            rewrite Hv3;
            reflexivity
          | cbn [GoEffects.on_normal] ].
        apply wp_hseq_step.
        eapply wp_hif_single; [az_eval_in_inv |].
        destruct (Bool.eqb (wordVal =? 0) false) eqn:Hnz; rh_bool_full.
        -- eapply wp_hreturn_single; [az_eval_in_inv |].
           cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post EntryHeap.with_entry].
           split; [rh_values_match_close |].
           unfold all_zero_post.
           rewrite <- HseqEq.
           rh_unfold_sem.
           split; [intros Hzero; lia |].
           split; [intros Hf; discriminate Hf |].
           intros HallZero.
           exfalso.
           apply Hnz.
           unfold wordVal, SliceOps.elements.
           cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
           rewrite firstn_segment_eq by lia.
           rewrite firstn_skipn_8 by lia.
           assert (Hbytes :
             forall k : Z,
               0 <= k < 8 ->
               nth (o0 + Z.to_nat off0 + Z.to_nat k) (SliceOps.contents h0 (Some b0)) 0 = 0).
           { intros k Hk.
             replace (o0 + Z.to_nat off0 + Z.to_nat k)%nat
               with (o0 + Z.to_nat (off0 + k))%nat by lia.
             rewrite <- (Hidx0 (off0 + k) ltac:(lia)).
             apply HallZero.
             lia. }
           pose proof (Hbytes 0 ltac:(lia)) as Hb0.
           pose proof (Hbytes 1 ltac:(lia)) as Hb1.
           pose proof (Hbytes 2 ltac:(lia)) as Hb2.
           pose proof (Hbytes 3 ltac:(lia)) as Hb3.
           pose proof (Hbytes 4 ltac:(lia)) as Hb4.
           pose proof (Hbytes 5 ltac:(lia)) as Hb5.
           pose proof (Hbytes 6 ltac:(lia)) as Hb6.
           pose proof (Hbytes 7 ltac:(lia)) as Hb7.
           cbn [Z.to_nat] in Hb0, Hb1, Hb2, Hb3, Hb4, Hb5, Hb6, Hb7.
           change (Pos.to_nat 1) with 1%nat in Hb1.
           change (Pos.to_nat 2) with 2%nat in Hb2.
           change (Pos.to_nat 3) with 3%nat in Hb3.
           change (Pos.to_nat 4) with 4%nat in Hb4.
           change (Pos.to_nat 5) with 5%nat in Hb5.
           change (Pos.to_nat 6) with 6%nat in Hb6.
           change (Pos.to_nat 7) with 7%nat in Hb7.
           rewrite Nat.add_0_r in Hb0.
           rewrite Hb0, Hb1, Hb2, Hb3, Hb4, Hb5, Hb6, Hb7.
           reflexivity.
        -- apply wp_hskip_single.
           cbn [GoEffects.on_normal].
           eapply wp_hassign_single;
             [ reflexivity
             | az_eval_in_inv
             | az_assign_in_inv
             | cbn [GoEffects.on_normal] ].
           rewrite Core.normalize64_identity
             by (unfold Core.signed64, Core.int64_half in *; lia).
           apply wp_hskip_single.
           cbn [GoEffects.on_normal].
           exists (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)), slen0, (off0 + 8).
           split; [az_lookup; exact Hdata0 |].
           split; [az_lookup; reflexivity |].
           split; [lia |].
           split.
           ++ unfold data_view_spec.
              split; [exact HlenEq0 |].
              split; [exact HlenLt0 |].
              split; [exact HovTy0 |].
              exists b0, o0, c0.
              repeat split; try assumption; try reflexivity; try lia.
           ++ split.
              ** intros index Hidx.
                 destruct (Z.ltb_spec index off0) as [Hbefore | Hcur];
                   [exact (Hpref0 index ltac:(lia)) |].
                 rewrite (Hidx0 index ltac:(lia)).
                 unfold wordVal, SliceOps.elements in Hnz.
                 cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap] in Hnz.
                 rewrite firstn_segment_eq in Hnz by lia.
                 rewrite firstn_skipn_8 in Hnz by lia.
                 assert (Hbi : forall k : nat,
                           0 <= nth (o0 + Z.to_nat off0 + k)
                                  (SliceOps.contents h0 (Some b0)) 0 < 256)
                   by (intro k; apply nth_elems_in_256; exact Hin0).
                 pose proof (Hbi 0%nat) as Hbb0.
                 rewrite Nat.add_0_r in Hbb0.
                 destruct (proj1 (decode_le64_zero_iff _ _ _ _ _ _ _ _
                                    Hbb0 (Hbi 1%nat) (Hbi 2%nat) (Hbi 3%nat)
                                    (Hbi 4%nat) (Hbi 5%nat) (Hbi 6%nat) (Hbi 7%nat)) Hnz)
                   as (Hz0 & Hz1 & Hz2 & Hz3 & Hz4 & Hz5 & Hz6 & Hz7).
                 assert (Hstep :
                   index = off0 \/ index = off0 + 1 \/
                   index = off0 + 2 \/ index = off0 + 3 \/
                   index = off0 + 4 \/ index = off0 + 5 \/
                   index = off0 + 6 \/ index = off0 + 7)
                   by lia.
                 destruct Hstep as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
                   [ exact Hz0
                   | replace (o0 + Z.to_nat (off0 + 1))%nat
                       with (o0 + Z.to_nat off0 + 1)%nat by lia; exact Hz1
                   | replace (o0 + Z.to_nat (off0 + 2))%nat
                       with (o0 + Z.to_nat off0 + 2)%nat by lia; exact Hz2
                   | replace (o0 + Z.to_nat (off0 + 3))%nat
                       with (o0 + Z.to_nat off0 + 3)%nat by lia; exact Hz3
                   | replace (o0 + Z.to_nat (off0 + 4))%nat
                       with (o0 + Z.to_nat off0 + 4)%nat by lia; exact Hz4
                   | replace (o0 + Z.to_nat (off0 + 5))%nat
                       with (o0 + Z.to_nat off0 + 5)%nat by lia; exact Hz5
                   | replace (o0 + Z.to_nat (off0 + 6))%nat
                       with (o0 + Z.to_nat off0 + 6)%nat by lia; exact Hz6
                   | replace (o0 + Z.to_nat (off0 + 7))%nat
                       with (o0 + Z.to_nat off0 + 7)%nat by lia; exact Hz7 ].
              ** split; [eexists; az_lookup; reflexivity |].
                 split;
                   [ eexists;
                     split; [az_lookup; reflexivity | apply SliceOps.value_of_typed]
                   |].
                 split;
                   [ exists wordVal;
                     split;
                       [ az_lookup; reflexivity
                       | rewrite Hnz; vm_compute; reflexivity ]
                   |].
                 split; [eexists; az_lookup; reflexivity |].
                 split; [az_lookup; exact Ht4_0 | az_lookup; exact Ht5_0].
      * apply wp_hbreak_single.
        cbn [GoEffects.on_break GoEffects.on_normal].
        repeat lazymatch goal with
          | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
              apply GoEffectsExt.wp_hseq_assoc_ext
          end.
        apply wp_hseq_step.
        eapply wp_hassign_single;
          [reflexivity | az_eval_in_inv | az_assign_in_inv | cbn [GoEffects.on_normal]].
        apply wp_hseq_step.
        eapply wp_hassign_single;
          [reflexivity | az_eval_in_inv | az_assign_in_inv | cbn [GoEffects.on_normal]].
        apply wp_hseq_step.
        eapply wp_hfor_single; [exact (all_zero_loop1_inv_eq [("data", arg)] h) | |].
        -- exists (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)), slen0, off0.
           repeat split;
             try (az_lookup; try eassumption; reflexivity);
             try lia;
             try (eexists; az_lookup; reflexivity).
           exists b0, o0, c0.
           repeat split; try assumption; try reflexivity; try lia.
        -- intros env1 h1 (ov1 & slen1 & off1 & Hdata1 & Hoff1 & HoffB1 & Hview1 &
                           Hpref1 & Ht4_1 & Ht5_1) _.
           cbn [E.eval_expr H.eval_expr].
           destruct Hview1 as (HlenEq1 & HlenLt1 & HovTy1 & b1 & o1 & c1 & -> &
                               Hcap1 & Hle1 & Hlt1 & Hints1 & Hin1 & Hidx1).
           apply wp_hseq_step.
           eapply wp_hcall_slice_single;
             [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
             | az_eval_in_inv
             | intro growth3;
               cbn [SliceOps.eval SliceOps.hdr_raw SliceOps.len];
               change
                 (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b1) o1 slen1 c1)))
                 with (SliceOps.Hdr (Some b1) o1 slen1 c1);
               cbn [SliceOps.len];
               erewrite assign_results_one by
                 (unfold SliceOps.vint;
                  try rewrite Core.normalize64_identity
                    by (unfold Core.signed64, Core.int64_half in *; lia);
                  az_assign_in_inv);
               cbn [GoEffects.on_normal] ].
           eapply wp_hif_single; [az_eval_in_inv |].
           destruct (off1 <? Z.of_nat slen1)%Z eqn:Hmore1; rh_bool_full.
           ++ apply wp_hseq_step.
              eapply wp_hcall_slice_single;
                [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
                | az_eval_in_inv
                | intro growth4;
                  cbn [SliceOps.eval SliceOps.in_range SliceOps.hdr_raw SliceOps.off
                       SliceOps.len SliceOps.cap SliceOps.blk];
                  change
                    (SliceOps.hdr_raw
                       (SliceOps.value_of (SliceOps.Hdr (Some b1) o1 slen1 c1)))
                    with (SliceOps.Hdr (Some b1) o1 slen1 c1);
                  cbn [SliceOps.off SliceOps.len SliceOps.cap SliceOps.blk];
                  unfold SliceOps.in_range;
                  replace ((0 <=? off1) && (off1 <? Z.of_nat slen1))%bool
                    with true by (rh_bool_full; lia);
                  cbv zeta iota;
                  set (byteVal :=
                    nth (o1 + Z.to_nat off1) (SliceOps.contents h1 (Some b1)) 0);
                  assert (HbyteBounds : 0 <= byteVal < 256)
                    by (apply nth_elems_in_256; exact Hin1);
                  unfold SliceOps.vint;
                  try rewrite Core.normalize64_identity
                    by (unfold Core.signed64, Core.int64_half in *; lia);
                  erewrite assign_results_one;
                  [ cbn [GoEffects.on_normal]
                  | apply assign_int_existing;
                    destruct Ht5_1 as [v5 Hv5];
                    exists v5; az_lookup; exact Hv5 ] ].
              eapply wp_hif_single; [az_eval_in_inv |].
              destruct (Bool.eqb (byteVal =? 0) false) eqn:Hbnz; rh_bool_full.
              ** eapply wp_hreturn_single; [az_eval_in_inv |].
                 cbn [GoEffects.ret_post GoEffects.arity
                      GoEffects.spec_post EntryHeap.with_entry].
                 split; [rh_values_match_close |].
                 unfold all_zero_post.
                 rewrite <- HseqEq.
                 rh_unfold_sem.
                 split; [intros Hzero; lia |].
                 split; [intros Hf; discriminate Hf |].
                 intros HallZero.
                 exfalso.
                 apply Hbnz.
                 unfold byteVal.
                 rewrite <- (Hidx1 off1 ltac:(lia)).
                 apply HallZero.
                 lia.
              ** apply wp_hskip_single.
                 cbn [GoEffects.on_normal].
                 eapply wp_hassign_single;
                   [ reflexivity
                   | az_eval_in_inv
                   | az_assign_in_inv
                   | cbn [GoEffects.on_normal] ].
                 rewrite Core.normalize64_identity
                   by (unfold Core.signed64, Core.int64_half in *; lia).
                 exists (SliceOps.value_of (SliceOps.Hdr (Some b1) o1 slen1 c1)),
                        slen1, (off1 + 1).
                 repeat split;
                   try (az_lookup; try eassumption; reflexivity);
                   try lia;
                   try (eexists; az_lookup; try eassumption; reflexivity).
                 --- exists b1, o1, c1.
                     repeat split; try assumption; try reflexivity; try lia.
                 --- intros index Hidx.
                     destruct (Z.ltb_spec index off1) as [Hbefore | Hcur];
                       [exact (Hpref1 index ltac:(lia)) |].
                     replace index with off1 by lia.
                     rewrite (Hidx1 off1 ltac:(lia)).
                     exact Hbnz.
           ++ apply wp_hbreak_single.
              cbn [GoEffects.on_break GoEffects.on_normal].
              eapply wp_hreturn_single; [az_eval_in_inv |].
              cbn [GoEffects.ret_post GoEffects.arity
                   GoEffects.spec_post EntryHeap.with_entry].
              split; [rh_values_match_close |].
              unfold all_zero_post.
              rewrite <- HseqEq.
              rh_unfold_sem.
              split; [intros _; reflexivity |].
              split;
                [ intros _ index Hidx; apply Hpref1; lia
                | intros _; reflexivity ].
Qed.

(**
  [all_zero_term] establishes termination of [AllZero] from every valid entry heap using
  the strictly decreasing measures [len(data) - offset].
*)
Local Lemma all_zero_term : goal_3.
Proof.
  unfold goal_3.
  apply (GoEffectsTotal.terminates_from_heap_of_tvc body _ rh_specs
           all_zero_tinvs all_zero_meas all_zero_ranks).
  cbn [GoEffectsTotal.tprogram_vc GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsTotal.tfn_vc, all_zero_tinvs, all_zero_meas, all_zero_ranks.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb
       GoEffectsTotal.rank_level GoEffectsTotal.rank_measure].
  split; [reflexivity |].
  intros a vals rho0 Hargs Hprep h Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  cbn [GoEffects.arg_values] in Hargs.
  destruct (H.lookup "data" a) as [rawVal |] eqn:Hlu; [| discriminate Hargs].
  cbn [option_map] in Hargs.
  injection Hargs as <-.
  unfold E.prepare_function, body, GoSlices.mk_func, exported_entry in Hprep.
  cbn -[H.values_match E.function_metadata_valid] in Hprep.
  replace (E.function_metadata_valid exported_program _) with true in Hprep
    by (vm_compute; reflexivity).
  cbn -[H.values_match] in Hprep.
  change (H.values_match [] []) with true in Hprep.
  cbn -[H.values_match] in Hprep.
  destruct (H.values_match [rawVal] [Memory.Interface]) eqn:Hvm; [| discriminate Hprep].
  inversion Hprep; subst; clear Hprep.
  change ((Memory.typed Memory.Interface rawVal && true)%bool = true) in Hvm.
  apply Bool.andb_true_iff in Hvm.
  destruct Hvm as [Hty _].
  destruct Hpre as (_ & Hreg & _ & Hin).
  assert (Hreg0 : Sem.slice_reg h [("data", rawVal)] "data")
    by (unfold Sem.slice_reg, GoSlices.slice_reg in *;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        rewrite Hlu in Hreg; exact Hreg).
  assert (Hin0_entry : Sem.slice_in h [("data", rawVal)] "data" 0 256)
    by (unfold Sem.slice_in, GoSlices.slice_in in *;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        rewrite Hlu in Hin; exact Hin).
  destruct (all_zero_data_view_entry [("data", rawVal)] h rawVal eq_refl Hty Hreg0 Hin0_entry)
    as (ownedVal & ownHeap & sliceLen & HownEval & Hview).
  apply twp_hseq_step.
  eapply twp_hcall_slice_single;
    [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
    | rh_step_eval
    | intro growth;
      rewrite HownEval;
      destruct Hview as (HlenEq & HlenLt & HownTy & Hcases);
      erewrite assign_results_one by
        (unfold StringOps4.assign_local; cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
         rewrite (same_shape_interface _ _ Hty HownTy); reflexivity);
      cbn [GoEffects.on_normal] ].
  repeat lazymatch goal with
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
        apply twp_hseq_assoc
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq _ _) _ _ _ _ =>
        apply twp_hseq_step
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HAssign _ _) _ _ _ _ =>
        eapply twp_hassign_single;
        [ az_eval_in_inv | rh_step_assign_local | cbn [GoEffects.on_normal] ]
    end.
  eapply twp_hfor_single;
    [ exact (all_zero_loop0_tinv_eq [("data", rawVal)])
    | exact (all_zero_loop0_meas_eq [("data", rawVal)])
    | |].
  - exists h.
    exists ownedVal, sliceLen, 0.
    split; [az_lookup; reflexivity |].
    split; [az_lookup; reflexivity |].
    split; [lia |].
    split; [unfold data_view_spec; repeat split; try assumption |].
    split; [intros ? ?; lia |].
    split; [exists 0; az_lookup; reflexivity |].
    split;
      [ exists (Memory.InterfaceValue None);
        split; [az_lookup; reflexivity | reflexivity]
      |].
    split;
      [ exists 0;
        split; [az_lookup; reflexivity | vm_compute; reflexivity]
      |].
    split; [exists false; az_lookup; reflexivity |].
    split; [az_lookup; reflexivity | az_lookup; reflexivity].
  - intros env0 h0 [hInit0 (ov0 & slen0 & off0 & Hdata0 & Hoff0 & HoffB0 & Hview0 &
                            Hpref0 & Ht0_0 & Ht1_0 & Ht2_0 & Ht3_0 & Ht4_0 & Ht5_0)] _.
    cbn [E.eval_expr H.eval_expr].
    destruct Hview0 as (HlenEq0 & HlenLt0 & HovTy0 & b0 & o0 & c0 & -> &
                        Hcap0 & Hle0 & Hlt0 & Hints0 & Hin0 & Hidx0).
    split.
    + unfold Sem.local_int, GoEffects.local_int, GoEffects.int.
      rewrite Hdata0, Hoff0.
      change (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)))
        with (SliceOps.Hdr (Some b0) o0 slen0 c0).
      cbn [SliceOps.len GoEffects.int_of].
      lia.
    + apply twp_hseq_step.
      eapply twp_hcall_slice_single;
        [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
        | az_eval_in_inv
        | intro growth0;
          cbn [SliceOps.eval SliceOps.hdr_raw SliceOps.len];
          change (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)))
            with (SliceOps.Hdr (Some b0) o0 slen0 c0);
          cbn [SliceOps.len];
          erewrite assign_results_one by
            (unfold SliceOps.vint;
             try rewrite Core.normalize64_identity
               by (unfold Core.signed64, Core.int64_half in *; lia);
             az_assign_in_inv);
          cbn [GoEffects.on_normal] ].
      eapply twp_hif_single; [az_eval_in_inv |].
      rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half in *; lia).
      destruct (off0 <=? Z.of_nat slen0 - 8)%Z eqn:Hmore8; rh_bool_full.
      * repeat lazymatch goal with
          | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
              apply twp_hseq_assoc
          end.
        apply twp_hseq_step.
        eapply twp_hcall_slice_single;
          [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
          | az_eval_in_inv
          | intro growth1;
            cbn [SliceOps.eval SliceOps.reslice SliceOps.hdr_raw SliceOps.off
                 SliceOps.len SliceOps.cap SliceOps.blk];
            change (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)))
              with (SliceOps.Hdr (Some b0) o0 slen0 c0);
            cbn [SliceOps.off SliceOps.len SliceOps.cap SliceOps.blk];
            rewrite Core.normalize64_identity
              by (unfold Core.signed64, Core.int64_half in *; lia);
            replace ((0 <=? off0) && (off0 <=? off0 + 8) && (off0 + 8 <=? Z.of_nat c0))%bool
              with true by (rh_bool_full; lia);
            cbv zeta iota;
            erewrite assign_results_one by az_assign_in_inv;
            cbn [GoEffects.on_normal] ].
        apply twp_hseq_step.
        eapply twp_hcall_slice_single;
          [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
          | az_eval_in_inv
          | intro growth2;
            cbn [SliceOps.eval SliceOps.endian_size SliceOps.endian_word_kind
                 SliceOps.reslice SliceOps.hdr_raw SliceOps.off
                 SliceOps.len SliceOps.cap SliceOps.blk];
            unfold SliceOps.reslice;
            cbn [SliceOps.off SliceOps.len SliceOps.cap SliceOps.blk];
            change (SliceOps.hdr_raw
                      (SliceOps.value_of
                         (SliceOps.Hdr (Some b0) (o0 + Z.to_nat off0)
                            (Z.to_nat (off0 + 8) - Z.to_nat off0) (c0 - Z.to_nat off0))))
              with (SliceOps.Hdr (Some b0) (o0 + Z.to_nat off0)
                      (Z.to_nat (off0 + 8) - Z.to_nat off0) (c0 - Z.to_nat off0));
            cbn [SliceOps.off SliceOps.len SliceOps.cap SliceOps.blk];
            replace (8 <=? Z.to_nat (off0 + 8) - Z.to_nat off0)%nat
              with true by (symmetry; apply Nat.leb_le; lia);
            cbv zeta iota;
            unfold SliceOps.decode_endian;
            match goal with
            | |- context [SliceOps.decode_le SliceOps.EW64 ?bs] =>
                set (wordVal := SliceOps.decode_le SliceOps.EW64 bs)
            end;
            assert (HwordBounds : 0 <= wordVal < 18446744073709551616)
              by apply decode_le64_bounds;
            unfold Words.of_Z;
            rewrite rh_normalize_uint64_id by lia;
            erewrite assign_results_one;
            [ cbn [GoEffects.on_normal]
            | apply assign_u64_existing;
              [ destruct Ht2_0 as [v2 [Hv2 Hval2]];
                exists v2;
                split; [az_lookup; exact Hv2 | exact Hval2]
              | apply Words.validb_true_iff;
                unfold Words.in_range;
                change (Words.lower_bound Words.Uint64) with 0;
                change (Words.upper_bound Words.Uint64) with 18446744073709551616;
                lia ] ] ].
        apply twp_hseq_step.
        eapply twp_hnumeric_single;
          [ az_eval_in_inv
          | rh_step_numeric_eval
          | unfold H.assign_local;
            destruct Ht3_0 as [v3 Hv3];
            az_lookup;
            rewrite Hv3;
            reflexivity
          | cbn [GoEffects.on_normal] ].
        apply twp_hseq_step.
        eapply twp_hif_single; [az_eval_in_inv |].
        destruct (Bool.eqb (wordVal =? 0) false) eqn:Hnz; rh_bool_full.
        -- eapply twp_hreturn_single; [az_eval_in_inv | exact I].
        -- apply twp_hskip_single.
           cbn [GoEffects.on_normal].
           eapply twp_hassign_single;
             [az_eval_in_inv | az_assign_in_inv | cbn [GoEffects.on_normal]].
           rewrite Core.normalize64_identity
             by (unfold Core.signed64, Core.int64_half in *; lia).
           apply twp_hskip_single.
           cbn [GoEffects.on_normal].
           split.
           ++ exists hInit0.
              exists (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)),
                     slen0, (off0 + 8).
              split; [az_lookup; exact Hdata0 |].
              split; [az_lookup; reflexivity |].
              split; [lia |].
              split.
              ** unfold data_view_spec.
                 split; [exact HlenEq0 |].
                 split; [exact HlenLt0 |].
                 split; [exact HovTy0 |].
                 exists b0, o0, c0.
                 repeat split; try assumption; try reflexivity; try lia.
              ** split.
                 --- intros index Hidx.
                     destruct (Z.ltb_spec index off0) as [Hbefore | Hcur];
                       [exact (Hpref0 index ltac:(lia)) |].
                     rewrite (Hidx0 index ltac:(lia)).
                     unfold wordVal, SliceOps.elements in Hnz.
                     cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap] in Hnz.
                     rewrite firstn_segment_eq in Hnz by lia.
                     rewrite firstn_skipn_8 in Hnz by lia.
                     assert (Hbi : forall k : nat,
                               0 <= nth (o0 + Z.to_nat off0 + k)
                                      (SliceOps.contents h0 (Some b0)) 0 < 256)
                       by (intro k; apply nth_elems_in_256; exact Hin0).
                     pose proof (Hbi 0%nat) as Hbb0.
                     rewrite Nat.add_0_r in Hbb0.
                     destruct (proj1 (decode_le64_zero_iff _ _ _ _ _ _ _ _
                                        Hbb0 (Hbi 1%nat) (Hbi 2%nat) (Hbi 3%nat)
                                        (Hbi 4%nat) (Hbi 5%nat) (Hbi 6%nat) (Hbi 7%nat)) Hnz)
                       as (Hz0 & Hz1 & Hz2 & Hz3 & Hz4 & Hz5 & Hz6 & Hz7).
                     assert (Hstep :
                       index = off0 \/ index = off0 + 1 \/
                       index = off0 + 2 \/ index = off0 + 3 \/
                       index = off0 + 4 \/ index = off0 + 5 \/
                       index = off0 + 6 \/ index = off0 + 7)
                       by lia.
                     destruct Hstep as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
                       [ exact Hz0
                       | replace (o0 + Z.to_nat (off0 + 1))%nat
                           with (o0 + Z.to_nat off0 + 1)%nat by lia; exact Hz1
                       | replace (o0 + Z.to_nat (off0 + 2))%nat
                           with (o0 + Z.to_nat off0 + 2)%nat by lia; exact Hz2
                       | replace (o0 + Z.to_nat (off0 + 3))%nat
                           with (o0 + Z.to_nat off0 + 3)%nat by lia; exact Hz3
                       | replace (o0 + Z.to_nat (off0 + 4))%nat
                           with (o0 + Z.to_nat off0 + 4)%nat by lia; exact Hz4
                       | replace (o0 + Z.to_nat (off0 + 5))%nat
                           with (o0 + Z.to_nat off0 + 5)%nat by lia; exact Hz5
                       | replace (o0 + Z.to_nat (off0 + 6))%nat
                           with (o0 + Z.to_nat off0 + 6)%nat by lia; exact Hz6
                       | replace (o0 + Z.to_nat (off0 + 7))%nat
                           with (o0 + Z.to_nat off0 + 7)%nat by lia; exact Hz7 ].
                 --- split; [eexists; az_lookup; reflexivity |].
                     split;
                       [ eexists;
                         split; [az_lookup; reflexivity | apply SliceOps.value_of_typed]
                       |].
                     split;
                       [ exists wordVal;
                         split;
                           [ az_lookup; reflexivity
                           | rewrite Hnz; vm_compute; reflexivity ]
                       |].
                     split; [eexists; az_lookup; reflexivity |].
                     split; [az_lookup; exact Ht4_0 | az_lookup; exact Ht5_0].
           ++ unfold Sem.local_int, GoEffects.local_int, GoEffects.int.
              az_lookup.
              rewrite Hdata0, Hoff0.
              change
                (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)))
                with (SliceOps.Hdr (Some b0) o0 slen0 c0).
              cbn [SliceOps.len GoEffects.int_of].
              lia.
      * apply twp_hbreak_single.
        cbn [GoEffects.on_break GoEffects.on_normal].
        repeat lazymatch goal with
          | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
              apply twp_hseq_assoc
          end.
        apply twp_hseq_step.
        eapply twp_hassign_single;
          [az_eval_in_inv | az_assign_in_inv | cbn [GoEffects.on_normal]].
        apply twp_hseq_step.
        eapply twp_hassign_single;
          [az_eval_in_inv | az_assign_in_inv | cbn [GoEffects.on_normal]].
        apply twp_hseq_step.
        eapply twp_hfor_single;
          [ exact (all_zero_loop1_tinv_eq [("data", rawVal)])
          | exact (all_zero_loop1_meas_eq [("data", rawVal)])
          | |].
        -- exists hInit0.
           exists (SliceOps.value_of (SliceOps.Hdr (Some b0) o0 slen0 c0)), slen0, off0.
           repeat split;
             try (az_lookup; try eassumption; reflexivity);
             try lia;
             try (eexists; az_lookup; reflexivity).
           exists b0, o0, c0.
           repeat split; try assumption; try reflexivity; try lia.
        -- intros env1 h1 [hInit1 (ov1 & slen1 & off1 & Hdata1 & Hoff1 & HoffB1 & Hview1 &
                                   Hpref1 & Ht4_1 & Ht5_1)] _.
           cbn [E.eval_expr H.eval_expr].
           destruct Hview1 as (HlenEq1 & HlenLt1 & HovTy1 & b1 & o1 & c1 & -> &
                               Hcap1 & Hle1 & Hlt1 & Hints1 & Hin1 & Hidx1).
           split.
           ++ unfold Sem.local_int, GoEffects.local_int, GoEffects.int.
              rewrite Hdata1, Hoff1.
              change
                (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b1) o1 slen1 c1)))
                with (SliceOps.Hdr (Some b1) o1 slen1 c1).
              cbn [SliceOps.len GoEffects.int_of].
              lia.
           ++ apply twp_hseq_step.
              eapply twp_hcall_slice_single;
                [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
                | az_eval_in_inv
                | intro growth3;
                  cbn [SliceOps.eval SliceOps.hdr_raw SliceOps.len];
                  change
                    (SliceOps.hdr_raw
                       (SliceOps.value_of (SliceOps.Hdr (Some b1) o1 slen1 c1)))
                    with (SliceOps.Hdr (Some b1) o1 slen1 c1);
                  cbn [SliceOps.len];
                  unfold SliceOps.vint;
                  try rewrite Core.normalize64_identity
                    by (unfold Core.signed64, Core.int64_half in *; lia);
                  erewrite assign_results_one by
                    (apply assign_int_existing;
                     destruct Ht4_1 as [v4 Hv4];
                     exists v4; az_lookup; exact Hv4);
                  cbn [GoEffects.on_normal] ].
              eapply twp_hif_single; [az_eval_in_inv |].
              destruct (off1 <? Z.of_nat slen1)%Z eqn:Hmore1; rh_bool_full.
              ** apply twp_hseq_step.
                 eapply twp_hcall_slice_single;
                   [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
                   | az_eval_in_inv
                   | intro growth4;
                     cbn [SliceOps.eval SliceOps.in_range SliceOps.hdr_raw SliceOps.off
                          SliceOps.len SliceOps.cap SliceOps.blk];
                     change
                       (SliceOps.hdr_raw
                          (SliceOps.value_of (SliceOps.Hdr (Some b1) o1 slen1 c1)))
                       with (SliceOps.Hdr (Some b1) o1 slen1 c1);
                     cbn [SliceOps.off SliceOps.len SliceOps.cap SliceOps.blk];
                     unfold SliceOps.in_range;
                     replace ((0 <=? off1) && (off1 <? Z.of_nat slen1))%bool
                       with true by (rh_bool_full; lia);
                     cbv zeta iota;
                     set (byteVal :=
                       nth (o1 + Z.to_nat off1) (SliceOps.contents h1 (Some b1)) 0);
                     assert (HbyteBounds : 0 <= byteVal < 256)
                       by (apply nth_elems_in_256; exact Hin1);
                     unfold SliceOps.vint;
                     try rewrite Core.normalize64_identity
                       by (unfold Core.signed64, Core.int64_half in *; lia);
                     erewrite assign_results_one by
                       (apply assign_int_existing;
                        destruct Ht5_1 as [v5 Hv5];
                        exists v5; az_lookup; exact Hv5);
                     cbn [GoEffects.on_normal] ].
                 eapply twp_hif_single; [az_eval_in_inv |].
                 destruct (Bool.eqb (byteVal =? 0) false) eqn:Hbnz; rh_bool_full.
                 --- eapply twp_hreturn_single; [az_eval_in_inv | exact I].
                 --- apply twp_hskip_single.
                     cbn [GoEffects.on_normal].
                     eapply twp_hassign_single;
                       [az_eval_in_inv | az_assign_in_inv | cbn [GoEffects.on_normal]].
                     rewrite Core.normalize64_identity
                       by (unfold Core.signed64, Core.int64_half in *; lia).
                     split.
                     +++ exists hInit1.
                         exists (SliceOps.value_of (SliceOps.Hdr (Some b1) o1 slen1 c1)),
                                slen1, (off1 + 1).
                         repeat split;
                           try (az_lookup; try eassumption; reflexivity);
                           try lia;
                           try (eexists; az_lookup; try eassumption; reflexivity).
                         *** exists b1, o1, c1.
                             repeat split; try assumption; try reflexivity; try lia.
                         *** intros index Hidx.
                             destruct (Z.ltb_spec index off1) as [Hbefore | Hcur];
                               [exact (Hpref1 index ltac:(lia)) |].
                             replace index with off1 by lia.
                             rewrite (Hidx1 off1 ltac:(lia)).
                             exact Hbnz.
                     +++ unfold Sem.local_int, GoEffects.local_int, GoEffects.int.
                         az_lookup.
                         rewrite Hdata1, Hoff1.
                         change
                           (SliceOps.hdr_raw
                              (SliceOps.value_of (SliceOps.Hdr (Some b1) o1 slen1 c1)))
                           with (SliceOps.Hdr (Some b1) o1 slen1 c1).
                         cbn [SliceOps.len GoEffects.int_of].
                         lia.
              ** apply twp_hbreak_single.
                 cbn [GoEffects.on_break GoEffects.on_normal].
                 eapply twp_hreturn_single; [az_eval_in_inv | exact I].
Qed.

(**
  [AllZero_contract] establishes the full contract for [wire.AllZero], including exact
  byte-zero equivalence, panic-freedom, and termination.
*)
Theorem AllZero_contract : subject_goal.
Proof.
  destruct all_zero_all as (Hholds & Hnopanic & _).
  split; [| split; [| split]].
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj2 (Hholds args heap results finalHeap Hpre Hrun)).
  - exact Hnopanic.
  - exact all_zero_term.
Qed.

(**
  [AllZero_contract_nostuck] establishes progress for [wire.AllZero].
*)
Theorem AllZero_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 all_zero_all)).
Qed.
