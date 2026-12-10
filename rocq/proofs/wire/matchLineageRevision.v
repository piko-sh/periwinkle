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
From RH.Subjects.proofs.wire.matchLineageRevision Require Import
  MatchLineageRevision_contract_subject.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [z64] is the canonical zero value of type [uint64] used as the element prototype for
  [uint64] value slices.
*)
Definition z64 : Memory.mem_value := Memory.zero (Memory.Word Words.Uint64).

(**
  [mlr_pre] states the entry precondition for [MatchLineageRevision]: the three lineage
  slices [fpLo], [fpHi], and [compatIDs] are registered [uint64] value slices of equal
  length.

  Takes [args] ([Sem.args]) which are the entry argument bindings.
  Takes [heap] ([Memory.heap]) which is the entry heap state.
*)
Definition mlr_pre (args : Sem.args) (heap : Memory.heap) : Prop :=
  True /\
  ((RSE.length (Sem.vword heap args "fpLo" z64) =
      RSE.length (Sem.vword heap args "fpHi" z64)) /\
   (RSE.length (Sem.vword heap args "fpLo" z64) =
      RSE.length (Sem.vword heap args "compatIDs" z64))) /\
  Sem.vslice_reg heap args "fpLo" /\
  EntryHeap.value_slice heap args "fpLo" z64 /\
  Sem.vslice_reg heap args "fpHi" /\
  EntryHeap.value_slice heap args "fpHi" z64 /\
  Sem.vslice_reg heap args "compatIDs" /\
  EntryHeap.value_slice heap args "compatIDs" z64.

(**
  [mlr_post] states the full functional postcondition of [MatchLineageRevision],
  covering heap preservation, result bounds, anti-downgrade matching on full headers,
  and strict exact-match gating.

  Takes [args] ([Sem.args]) which are the entry argument bindings.
  Takes [heap] ([Memory.heap]) which is the entry heap state.
  Takes [result] ([Sem.result]) which is the returned index value list.
  Takes [post_heap] ([Memory.heap]) which is the exit heap state.
*)
Definition mlr_post
    (args : Sem.args)
    (heap : Memory.heap)
    (result : Sem.result)
    (post_heap : Memory.heap) : Prop :=
  post_heap = heap /\
  (Sem.result_int result >= -1 /\
   Sem.result_int result < RSE.length (Sem.vword heap args "compatIDs" z64)) /\
  (forall full_hdr exact_req hdr_lo hdr_hi hdr_cid,
    H.lookup "fullHeader" args = Some (Memory.Leaf (Core.VBool full_hdr)) ->
    H.lookup "exactRequired" args = Some (Memory.Leaf (Core.VBool exact_req)) ->
    H.lookup "headerFPLo" args = Some (Memory.WordValue (Words.Word Words.Uint64 hdr_lo)) ->
    H.lookup "headerFPHi" args = Some (Memory.WordValue (Words.Word Words.Uint64 hdr_hi)) ->
    H.lookup "headerCompatID" args =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_cid)) ->
    (full_hdr = true ->
      forall idx,
        0 <= idx < RSE.length (Sem.vword heap args "compatIDs" z64) ->
        hdr_lo = RSE.index (Sem.vword heap args "fpLo" z64) idx ->
        hdr_hi = RSE.index (Sem.vword heap args "fpHi" z64) idx ->
        (forall prev_idx,
          0 <= prev_idx < idx ->
          ~ (hdr_lo = RSE.index (Sem.vword heap args "fpLo" z64) prev_idx /\
             hdr_hi = RSE.index (Sem.vword heap args "fpHi" z64) prev_idx)) ->
        (hdr_cid = RSE.index (Sem.vword heap args "compatIDs" z64) idx ->
          Sem.result_int result = idx) /\
        (hdr_cid <> RSE.index (Sem.vword heap args "compatIDs" z64) idx ->
          Sem.result_int result = -1)) /\
    (full_hdr = true ->
      exact_req = true ->
      (forall idx,
        0 <= idx < RSE.length (Sem.vword heap args "compatIDs" z64) ->
        ~ (hdr_lo = RSE.index (Sem.vword heap args "fpLo" z64) idx /\
           hdr_hi = RSE.index (Sem.vword heap args "fpHi" z64) idx)) ->
      Sem.result_int result = -1)).

(**
  [vget_spec] relates an entry value slice [orig_val] to its owned view [owned_val] of
  length [len], giving exact element reads via [#vslice.get].

  Takes [heap] ([Memory.heap]) which is the heap state.
  Takes [orig_val] ([Memory.mem_value]) which is the original slice argument.
  Takes [owned_val] ([Memory.mem_value]) which is the owned slice handle.
  Takes [len] ([nat]) which is the length of the slice.
*)
Local Definition vget_spec
    (heap : Memory.heap)
    (orig_val owned_val : Memory.mem_value)
    (len : nat) : Prop :=
  SliceOps.len (SliceOps.hdr_raw owned_val) = len /\
  Z.of_nat len = RSE.length (GoSlices.vword_of heap (Some orig_val) z64) /\
  Z.of_nat len < Core.int64_half /\
  forall gen idx,
    0 <= idx < Z.of_nat len ->
    SliceOps.veval gen SliceOps.VGet
      [Memory.zero (Memory.Word Words.Uint64); owned_val; Memory.Leaf (Core.VInt idx)]
      heap =
      SliceOps.Values
        [Memory.WordValue
          (Words.Word Words.Uint64
            (RSE.index (GoSlices.vword_of heap (Some orig_val) z64) idx))]
        heap /\
    Words.validb Words.Uint64
      (RSE.index (GoSlices.vword_of heap (Some orig_val) z64) idx) = true.

(**
  [mlr_t0] records the shape and validity invariants of all temporary registers written
  inside the first (fingerprint) scan loop of [MatchLineageRevision].

  Takes [env] ([E.env]) which is the current local environment.
*)
Local Definition mlr_t0 (env : E.env) : Prop :=
  (exists val,
    H.lookup "#t5" env = Some (Memory.WordValue (Words.Word Words.Uint64 val)) /\
    Words.validb Words.Uint64 val = true) /\
  (exists flag, H.lookup "#t6" env = Some (Memory.Leaf (Core.VBool flag))) /\
  (exists flag, H.lookup "#t9" env = Some (Memory.Leaf (Core.VBool flag))) /\
  (exists val,
    H.lookup "#t7" env = Some (Memory.WordValue (Words.Word Words.Uint64 val)) /\
    Words.validb Words.Uint64 val = true) /\
  (exists flag, H.lookup "#t8" env = Some (Memory.Leaf (Core.VBool flag))) /\
  (exists val,
    H.lookup "#t10" env = Some (Memory.WordValue (Words.Word Words.Uint64 val)) /\
    Words.validb Words.Uint64 val = true) /\
  (exists flag, H.lookup "#t11" env = Some (Memory.Leaf (Core.VBool flag))).

(**
  [mlr_inv0] is the loop invariant for loop 0 (exact fingerprint search) of
  [MatchLineageRevision], recording that no prior index matched both halves of the
  header fingerprint.

  Takes [init_env] ([E.env]) which is the entry environment.
  Takes [init_heap] ([Memory.heap]) which is the entry heap.
  Takes [env] ([E.env]) which is the loop environment.
  Takes [heap] ([Memory.heap]) which is the loop heap.
*)
Local Definition mlr_inv0
    (init_env : E.env)
    (init_heap : Memory.heap)
    (env : E.env)
    (heap : Memory.heap) : Prop :=
  heap = init_heap /\
  exists exact_req hdr_lo hdr_hi hdr_cid vlo vhi vcid vlo' vhi' vcid' len idx,
    H.lookup "fullHeader" init_env = Some (Memory.Leaf (Core.VBool true)) /\
    H.lookup "exactRequired" init_env = Some (Memory.Leaf (Core.VBool exact_req)) /\
    H.lookup "exactRequired" env = Some (Memory.Leaf (Core.VBool exact_req)) /\
    H.lookup "headerFPLo" init_env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_lo)) /\
    H.lookup "headerFPLo" env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_lo)) /\
    Words.validb Words.Uint64 hdr_lo = true /\
    H.lookup "headerFPHi" init_env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_hi)) /\
    H.lookup "headerFPHi" env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_hi)) /\
    Words.validb Words.Uint64 hdr_hi = true /\
    H.lookup "headerCompatID" init_env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_cid)) /\
    H.lookup "headerCompatID" env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_cid)) /\
    Words.validb Words.Uint64 hdr_cid = true /\
    H.lookup "fpLo" init_env = Some vlo /\
    H.lookup "fpHi" init_env = Some vhi /\
    H.lookup "compatIDs" init_env = Some vcid /\
    H.lookup "fpLo" env = Some vlo' /\
    H.lookup "fpHi" env = Some vhi' /\
    H.lookup "compatIDs" env = Some vcid' /\
    vget_spec init_heap vlo vlo' len /\
    vget_spec init_heap vhi vhi' len /\
    vget_spec init_heap vcid vcid' len /\
    H.lookup "#t12" env = Some (Memory.Leaf (Core.VInt (Z.of_nat len))) /\
    H.lookup "index" env = Some (Memory.Leaf (Core.VInt idx)) /\
    0 <= idx <= Z.of_nat len /\
    (forall prev_idx,
      0 <= prev_idx < idx ->
      ~ (hdr_lo = RSE.index (GoSlices.vword_of init_heap (Some vlo) z64) prev_idx /\
         hdr_hi = RSE.index (GoSlices.vword_of init_heap (Some vhi) z64) prev_idx)) /\
    mlr_t0 env /\
    H.lookup "#t15" env = None /\
    H.lookup "index#1" env = None /\
    H.lookup "#t13" env = None /\
    H.lookup "#t14" env = None.

(**
  [mlr_inv1] is the loop invariant for loop 1 (compatibility-ID fallback scan) of
  [MatchLineageRevision], recording that either [fullHeader] is false or exact matching
  was not required and no fingerprint matched.

  Takes [init_env] ([E.env]) which is the entry environment.
  Takes [init_heap] ([Memory.heap]) which is the entry heap.
  Takes [env] ([E.env]) which is the loop environment.
  Takes [heap] ([Memory.heap]) which is the loop heap.
*)
Local Definition mlr_inv1
    (init_env : E.env)
    (init_heap : Memory.heap)
    (env : E.env)
    (heap : Memory.heap) : Prop :=
  heap = init_heap /\
  exists full_hdr exact_req hdr_lo hdr_hi hdr_cid vlo vhi vcid vcid' len idx1,
    H.lookup "fullHeader" init_env = Some (Memory.Leaf (Core.VBool full_hdr)) /\
    H.lookup "exactRequired" init_env = Some (Memory.Leaf (Core.VBool exact_req)) /\
    H.lookup "headerFPLo" init_env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_lo)) /\
    H.lookup "headerFPHi" init_env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_hi)) /\
    H.lookup "headerCompatID" init_env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_cid)) /\
    H.lookup "headerCompatID" env =
      Some (Memory.WordValue (Words.Word Words.Uint64 hdr_cid)) /\
    Words.validb Words.Uint64 hdr_cid = true /\
    H.lookup "fpLo" init_env = Some vlo /\
    H.lookup "fpHi" init_env = Some vhi /\
    H.lookup "compatIDs" init_env = Some vcid /\
    H.lookup "compatIDs" env = Some vcid' /\
    vget_spec init_heap vcid vcid' len /\
    H.lookup "#t15" env = Some (Memory.Leaf (Core.VInt (Z.of_nat len))) /\
    H.lookup "index#1" env = Some (Memory.Leaf (Core.VInt idx1)) /\
    0 <= idx1 <= Z.of_nat len /\
    (full_hdr = false \/
     (exact_req = false /\
      forall idx,
        0 <= idx < Z.of_nat len ->
        ~ (hdr_lo = RSE.index (GoSlices.vword_of init_heap (Some vlo) z64) idx /\
           hdr_hi = RSE.index (GoSlices.vword_of init_heap (Some vhi) z64) idx))) /\
    (exists val,
      H.lookup "#t13" env = Some (Memory.WordValue (Words.Word Words.Uint64 val)) /\
      Words.validb Words.Uint64 val = true) /\
    (exists flag, H.lookup "#t14" env = Some (Memory.Leaf (Core.VBool flag))).

(**
  [mlr_invs] attaches [mlr_inv0] and [mlr_inv1] to loops 0 and 1 of
  [MatchLineageRevision] for partial correctness verification.

  Takes [fn_name] ([string]) which is the function name queried.
  Takes [init_env] ([E.env]) which is the entry environment.
  Takes [init_heap] ([Memory.heap]) which is the entry heap.
*)
Local Definition mlr_invs
    (fn_name : string)
    (init_env : E.env)
    (init_heap : Memory.heap) : Sem.invariants :=
  if String.eqb fn_name "MatchLineageRevision" then
    [ (Sem.loop_of body "MatchLineageRevision" 0, mlr_inv0 init_env init_heap);
      (Sem.loop_of body "MatchLineageRevision" 1, mlr_inv1 init_env init_heap) ]
  else
    [].

(**
  [mlr_tinvs] existentially abstracts the entry heap in [mlr_inv0] and [mlr_inv1] for
  total correctness verification.

  Takes [fn_name] ([string]) which is the function name queried.
  Takes [init_env] ([E.env]) which is the entry environment.
*)
Local Definition mlr_tinvs (fn_name : string) (init_env : E.env) : GoEffects.invariants :=
  if String.eqb fn_name "MatchLineageRevision" then
    [ (Sem.loop_of body "MatchLineageRevision" 0,
       fun env heap => exists init_heap, mlr_inv0 init_env init_heap env heap);
      (Sem.loop_of body "MatchLineageRevision" 1,
       fun env heap => exists init_heap, mlr_inv1 init_env init_heap env heap) ]
  else
    [].

(**
  [mlr_ranks] assigns a constant call-graph rank to [MatchLineageRevision].

  Takes [fn_id] ([string]) which is the function identifier queried.
*)
Local Definition mlr_ranks (fn_id : string) : GoEffectsTotal.rank :=
  if String.eqb fn_id "MatchLineageRevision" then
    GoEffectsTotal.Rank 1 (fun _ _ => 0)
  else
    GoEffectsTotal.no_rank.

(**
  [mlr_meas] supplies decreasing termination measures for loops 0 and 1 of
  [MatchLineageRevision].

  Takes [fn_name] ([string]) which is the function name queried.
  Takes [init_env] ([E.env]) which is the entry environment.
*)
Local Definition mlr_meas (fn_name : string) (init_env : E.env) : GoEffectsTotal.measures :=
  if String.eqb fn_name "MatchLineageRevision" then
    [ (Sem.loop_of body "MatchLineageRevision" 0,
       fun env _ => Sem.local_int env "#t12" - Sem.local_int env "index");
      (Sem.loop_of body "MatchLineageRevision" 1,
       fun env _ => Sem.local_int env "#t15" - Sem.local_int env "index#1") ]
  else
    [].

(**
  [res_int] simplifies [Sem.result_int] on a singleton integer return value.

  Takes [val] ([Z]) which is the returned integer.
*)
Local Lemma res_int val : Sem.result_int [Memory.Leaf (Core.VInt val)] = val.
Proof.
  reflexivity.
Qed.

(**
  [lint_v] evaluates [Sem.local_int] when a local register holds an integer leaf.

  Takes [env] ([E.env]) which is the local environment.
  Takes [slot_name] ([string]) which is the register name.
  Takes [val] ([Z]) which is the stored integer.
*)
Local Lemma lint_v env slot_name val :
  H.lookup slot_name env = Some (Memory.Leaf (Core.VInt val)) ->
  Sem.local_int env slot_name = val.
Proof.
  intros Hlookup.
  unfold Sem.local_int, GoEffects.local_int, GoEffects.int.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [hdr_raw_of] recovers the raw slice header from a constructed slice value.

  Takes [blk] ([nat]) which is the backing block identifier.
  Takes [off] ([nat]) which is the starting offset.
  Takes [len] ([nat]) which is the slice length.
  Takes [cap] ([nat]) which is the slice capacity.
*)
Local Lemma hdr_raw_of blk off len cap :
  SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some blk) off len cap)) =
    SliceOps.Hdr (Some blk) off len cap.
Proof.
  unfold SliceOps.hdr_raw, SliceOps.value_of.
  cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap].
  rewrite String.eqb_refl.
  reflexivity.
Qed.

(**
  [sv64] checks scalar validity for a signed 64-bit integer within bounds.

  Takes [val] ([Z]) which is the signed integer value.
*)
Local Lemma sv64 val :
  - Core.int64_half <= val < Core.int64_half ->
  Memory.scalar_valid Core.TInt (Core.VInt val) = true.
Proof.
  unfold Core.int64_half.
  intros [Hlow Hhigh].
  exact (GoEffectsExt.scalar_valid_int64_ext val Hlow Hhigh).
Qed.

(**
  [vown_spec] establishes [vget_spec] and shape compatibility for the result of
  [#vslice.own] on a valid registered [uint64] value slice.

  Takes [gen] ([SliceOps.gen]) which is the generator token.
  Takes [heap] ([Memory.heap]) which is the heap state.
  Takes [slice_val] ([Memory.mem_value]) which is the entry value slice.
*)
Local Lemma vown_spec gen heap slice_val :
  SliceOps.vok heap slice_val ->
  Memory.typed Memory.Interface slice_val = true ->
  exists owned_val,
    SliceOps.veval gen SliceOps.VOwn [slice_val] heap =
      SliceOps.Values [owned_val] heap /\
    StringOps4.H.same_shape slice_val owned_val = true /\
    vget_spec heap slice_val owned_val (SliceOps.vlen slice_val).
Proof.
  intros Hvok Htv.
  destruct (EntryHeap.typed_interface_inv slice_val Htv) as [ix [Hvx Hvv]].
  unfold SliceOps.vok in Hvok.
  destruct (SliceOps.hdr_opt slice_val) as [[[[blk off] len] cap] |] eqn:Hhdr.
  - destruct (SliceOps.hdr_opt_view slice_val blk off len cap Hhdr) as (_ & _ & Hle & Hlt).
    exists (SliceOps.value_of (SliceOps.Hdr (Some blk) off len cap)).
    split.
    + cbn [SliceOps.veval].
      rewrite Hhdr.
      reflexivity.
    + split.
      * rewrite Hvx.
        unfold StringOps4.H.same_shape.
        cbn in Hvv |- *.
        rewrite Hvv.
        reflexivity.
      * unfold vget_spec.
        rewrite hdr_raw_of.
        cbn [SliceOps.len].
        unfold SliceOps.vlen.
        rewrite Hhdr.
        split; [reflexivity |].
        split.
        -- unfold GoSlices.vword_of, RSE.length.
           cbn [RSE.elems].
           rewrite SliceOps.length_vword_elems.
           unfold SliceOps.vlen.
           rewrite Hhdr.
           reflexivity.
        -- split; [lia |].
           intros gen0 idx Hidx.
           change (Memory.zero (Memory.Word Words.Uint64)) with z64.
           cbn [SliceOps.veval].
           rewrite hdr_raw_of.
           unfold SliceOps.in_range.
           cbn [SliceOps.len SliceOps.off SliceOps.blk].
           rewrite (proj2 (Z.leb_le 0 idx) (proj1 Hidx)).
           rewrite (proj2 (Z.ltb_lt idx (Z.of_nat len)) (proj2 Hidx)).
           cbn [andb].
           set (elem := nth (off + Z.to_nat idx) (SliceOps.vcontents heap (Some blk)) z64).
           assert (Hz64 : z64 = Memory.WordValue (Words.Word Words.Uint64 0))
             by (vm_compute; reflexivity).
           pose proof (SliceOps.conform_word_eq (Words.Word Words.Uint64 0) elem) as Hcw.
           pose proof (SliceOps.cword_kind (Words.Word Words.Uint64 0) elem) as Hwk.
           pose proof (SliceOps.conform_valid z64 elem (ltac:(vm_compute; reflexivity)))
             as Hcv.
           rewrite Hz64 in Hcv |- *.
           rewrite Hcw in Hcv |- *.
           destruct (SliceOps.cword (Words.Word Words.Uint64 0) elem) as [wk wz] eqn:Hcw0.
           cbn [Words.value_kind] in Hwk.
           subst wk.
           cbn [Memory.value_valid Words.value_validb] in Hcv.
           assert (Hix : RSE.index (GoSlices.vword_of heap (Some slice_val) z64) idx = wz).
           {
             unfold GoSlices.vword_of, RSE.index, RSE.length.
             cbn [RSE.elems].
             rewrite SliceOps.length_vword_elems.
             unfold SliceOps.vlen.
             rewrite Hhdr.
             rewrite (proj2 (Z.leb_le 0 idx) (proj1 Hidx)).
             rewrite (proj2 (Z.ltb_lt idx (Z.of_nat len)) (proj2 Hidx)).
             cbn [andb].
             rewrite SliceOps.nth_vword_elems by (unfold SliceOps.vlen; rewrite Hhdr; lia).
             rewrite (SliceOps.nth_velems_hdr heap slice_val blk off len cap
               (Z.to_nat idx) Hhdr ltac:(lia)).
             rewrite (nth_indep _ (Memory.RecordValue []) z64) by lia.
             fold elem.
             rewrite Hz64, Hcw.
             reflexivity.
           }
           rewrite Hz64 in Hix.
           rewrite Hix.
           split; [reflexivity | exact Hcv].
  - subst slice_val.
    exists (Memory.InterfaceValue None).
    split; [reflexivity |].
    split; [reflexivity |].
    unfold vget_spec, SliceOps.vlen, SliceOps.hdr_opt.
    cbn.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [unfold Core.int64_half; lia |].
    intros gen0 idx Hidx.
    lia.
Qed.

(**
  [sc_vown] identifies the [#vslice.own] intrinsic in [body].
*)
Local Lemma sc_vown :
  SliceOps.slice_call (GoEffects.program body) "#vslice.own" =
    Some (SliceOps.Vals SliceOps.VOwn).
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_len] identifies the [#slice.len] intrinsic in [body].
*)
Local Lemma sc_len :
  SliceOps.slice_call (GoEffects.program body) "#slice.len" = Some SliceOps.Len.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [sc_vget] identifies the [#vslice.get] intrinsic in [body].
*)
Local Lemma sc_vget :
  SliceOps.slice_call (GoEffects.program body) "#vslice.get" =
    Some (SliceOps.Vals SliceOps.VGet).
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [twp_assoc] right-associates sequential composition under total weakest preconditions.

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [stmt1], [stmt2], and [stmt3] ([E.stmt]) which are the sequenced statements.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the heap state.
*)
Local Lemma twp_assoc prog specs ranks level bound invs meas stmt1 stmt2 stmt3
    post ret_post env heap :
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq stmt1 (E.HSeq stmt2 stmt3)) post ret_post env heap ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq (E.HSeq stmt1 stmt2) stmt3) post ret_post env heap.
Proof.
  exact (fun Htwp => Htwp).
Qed.

(**
  [asgn_u64] simplifies [StringOps4.assign_local] when writing a valid [uint64] word to
  a slot already holding a valid [uint64] word.

  Takes [slot_name] ([string]) which is the target register.
  Takes [val] ([Z]) which is the unsigned 64-bit value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_u64 slot_name val env :
  (exists prev_val,
    H.lookup slot_name env = Some (Memory.WordValue (Words.Word Words.Uint64 prev_val)) /\
    Words.validb Words.Uint64 prev_val = true) ->
  Words.validb Words.Uint64 val = true ->
  StringOps4.assign_local slot_name (Memory.WordValue (Words.Word Words.Uint64 val)) env =
    Some (H.update slot_name (Memory.WordValue (Words.Word Words.Uint64 val)) env).
Proof.
  intros [prev_val [Hlookup Hprev]] Hval.
  unfold StringOps4.assign_local.
  rewrite Hlookup.
  unfold StringOps4.H.same_shape, Words.value_validb.
  cbn.
  rewrite Hprev, Hval.
  reflexivity.
Qed.

(**
  [asgn_b1] simplifies [H.assign_local] when writing a boolean to a slot already holding
  a boolean.

  Takes [slot_name] ([string]) which is the target register.
  Takes [flag] ([bool]) which is the boolean value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_b1 slot_name flag env :
  (exists prev_flag, H.lookup slot_name env = Some (Memory.Leaf (Core.VBool prev_flag))) ->
  H.assign_local slot_name (Memory.Leaf (Core.VBool flag)) env =
    Some (H.update slot_name (Memory.Leaf (Core.VBool flag)) env).
Proof.
  intros [prev_flag Hlookup].
  unfold H.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [asgn_b2] lifts [asgn_b1] to [StringOps4.assign_local].

  Takes [slot_name] ([string]) which is the target register.
  Takes [flag] ([bool]) which is the boolean value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_b2 slot_name flag env :
  (exists prev_flag, H.lookup slot_name env = Some (Memory.Leaf (Core.VBool prev_flag))) ->
  StringOps4.assign_local slot_name (Memory.Leaf (Core.VBool flag)) env =
    Some (H.update slot_name (Memory.Leaf (Core.VBool flag)) env).
Proof.
  intros Hlookup.
  exact (StringOps4.assign_local_extends _ _ _ _ (asgn_b1 slot_name flag env Hlookup)).
Qed.

(**
  [asgn_i] simplifies [StringOps4.assign_local] when writing an integer to a slot
  already holding an integer.

  Takes [slot_name] ([string]) which is the target register.
  Takes [val] ([Z]) which is the integer value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_i slot_name val env :
  (exists prev_val, H.lookup slot_name env = Some (Memory.Leaf (Core.VInt prev_val))) ->
  StringOps4.assign_local slot_name (Memory.Leaf (Core.VInt val)) env =
    Some (H.update slot_name (Memory.Leaf (Core.VInt val)) env).
Proof.
  intros [prev_val Hlookup].
  unfold StringOps4.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [asgn_fresh] simplifies [StringOps4.assign_local] for an unbound register slot.

  Takes [slot_name] ([string]) which is the fresh register.
  Takes [val] ([Memory.mem_value]) which is the value written.
  Takes [env] ([E.env]) which is the current environment.
*)
Local Lemma asgn_fresh slot_name val env :
  H.lookup slot_name env = None ->
  StringOps4.assign_local slot_name val env = Some (H.update slot_name val env).
Proof.
  intros Hlookup.
  unfold StringOps4.assign_local.
  rewrite Hlookup.
  reflexivity.
Qed.

(**
  [cmp_u64] evaluates equality comparison on two valid [uint64] words.

  Takes [lhs] and [rhs] ([Z]) which are the two unsigned 64-bit operands.
*)
Local Lemma cmp_u64 lhs rhs :
  Words.validb Words.Uint64 lhs = true ->
  Words.validb Words.Uint64 rhs = true ->
  Operations.compare Operations.Eq
    (Words.Word Words.Uint64 lhs)
    (Words.Word Words.Uint64 rhs) = Some (lhs =? rhs).
Proof.
  intros Hlhs Hrhs.
  unfold Operations.compare, Operations.compatible, Words.value_validb.
  cbn.
  rewrite Hlhs, Hrhs.
  reflexivity.
Qed.

(**
  [prim4_asgn] discharges a level-4 primitive assignment step once the right-hand side
  evaluates and [StringOps4.assign_local] succeeds.

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [panic_ok] ([Prop]) which is the panic obligation.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [level] ([nat]) which is the semantics level (at least 4).
  Takes [slot_name] ([string]) which is the assigned register.
  Takes [rhs] ([E.expr]) which is the assigned expression.
  Takes [val] ([Memory.mem_value]) which is the evaluated value.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [env] and [next_env] ([E.env]) which are the before and after environments.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Lemma prim4_asgn prog panic_ok strict level slot_name rhs val post env next_env heap :
  (4 <= level)%nat ->
  E.eval_expr prog rhs env = Some val ->
  StringOps4.assign_local slot_name val env = Some next_env ->
  GoEffects.on_normal post next_env heap ->
  GoEffectsExt.prim4 prog panic_ok strict level
    (H.HAssign slot_name (E.lower_expr prog env rhs)) post env heap.
Proof.
  intros Hlvl Heval Hasgn Hpost.
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, StringOps4.heap_execute,
    StringOps4.write_register, E.lower_expr.
  rewrite (proj2 (Nat.leb_le 4 level) Hlvl), Heval.
  cbn [H.eval_expr].
  rewrite Hasgn.
  exact Hpost.
Qed.

(**
  [scbn] simplifies expression evaluation and assignment primitives without expanding
  environment lookups.
*)
Local Ltac scbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results StringOps4.heap_execute
       StringOps4.write_register StringOps4.assign_results StringOps4.assign_local
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr Core.eval_bin
       option_map Nat.leb Nat.eqb Memory.value_valid Words.value_validb
       SliceOps.vint Numeric.eval Operations.compare Operations.compatible
       Words.value_kind Words.value_integer Words.kind_eqb andb orb].

(**
  [lcbn] extends [scbn] to also reduce concrete environment lookups and updates.
*)
Local Ltac lcbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results StringOps4.heap_execute
       StringOps4.write_register StringOps4.assign_results StringOps4.assign_local
       E.lower_expr E.eval_expr E.eval_values StringOps4.H.eval_expr Core.eval_bin
       option_map Nat.leb Nat.eqb Memory.value_valid Words.value_validb
       SliceOps.vint Numeric.eval Operations.compare Operations.compatible
       Words.value_kind Words.value_integer Words.kind_eqb andb orb
       H.lookup H.update String.eqb Ascii.eqb Bool.eqb].

(**
  [hcbn] extends [lcbn] to also reduce shape-equality predicates.
*)
Local Ltac hcbn :=
  cbn [GoEffects.on_normal GoEffectsExt.prim4 GoEffectsExt.hexec
       GoEffectsTotal.top_level GoEffectsExt.w_results StringOps4.heap_execute
       StringOps4.write_register StringOps4.assign_results StringOps4.assign_local
       StringOps4.H.same_shape Control.same_shape E.lower_expr E.eval_expr
       E.eval_values StringOps4.H.eval_expr Core.eval_bin option_map Nat.leb
       Nat.eqb Memory.value_valid Words.value_validb SliceOps.vint Numeric.eval
       Operations.compare Operations.compatible Words.value_kind
       Words.value_integer Words.kind_eqb andb orb H.lookup H.update
       String.eqb Ascii.eqb Bool.eqb].

(**
  [lup_eq] resolves a lookup on the key most recently written by [H.update].

  Takes [key] ([string]) which is the looked-up register name.
  Takes [val] ([Memory.mem_value]) which is the stored value.
  Takes [env] ([E.env]) which is the underlying environment.
*)
Local Lemma lup_eq key val env : H.lookup key (H.update key val env) = Some val.
Proof.
  rewrite GoEffects.lookup_update, String.eqb_refl.
  reflexivity.
Qed.

(**
  [lup_neq] skips an [H.update] on a distinct register key.

  Takes [key] ([string]) which is the looked-up register name.
  Takes [other_key] ([string]) which is the updated register name.
  Takes [val] ([Memory.mem_value]) which is the updated value.
  Takes [env] ([E.env]) which is the underlying environment.
*)
Local Lemma lup_neq key other_key val env :
  String.eqb key other_key = false ->
  H.lookup key (H.update other_key val env) = H.lookup key env.
Proof.
  intros Hneq.
  rewrite GoEffects.lookup_update, Hneq.
  reflexivity.
Qed.

(**
  [lup] repeatedly simplifies [H.lookup] over nested [H.update] layers.
*)
Local Ltac lup :=
  repeat match goal with
  | |- context [H.lookup ?key (H.update ?other_key ?val ?env)] =>
      first
        [ rewrite (lup_eq key val env)
        | rewrite (lup_neq key other_key val env) by (vm_compute; reflexivity) ]
  end.

(**
  [reduce_ifs] evaluates decidable loop-table conditionals in the goal via [vm_compute]
  and removes the resulting [if] expressions.
*)
Local Ltac reduce_ifs :=
  repeat match goal with
  | |- context [if ?cond then _ else _] =>
      match cond with
      | true => fail 1
      | false => fail 1
      | _ =>
          first
            [ replace cond with false by (vm_compute; reflexivity)
            | replace cond with true by (vm_compute; reflexivity) ];
          cbv iota
      end
  end.

(**
  [hide1] abstracts a subterm behind a fresh variable to prevent [cbn] from unfolding
  continuations during symbolic stepping.

  Takes [T] ([Type]) which is the type of the abstracted subterm.
  Takes [pred] ([T -> Prop]) which is the goal context.
  Takes [term] ([T]) which is the subterm to hide.
*)
Local Lemma hide1 {T : Type} (pred : T -> Prop) (term : T) :
  (forall hidden, hidden = term -> pred hidden) -> pred term.
Proof.
  intros Hpred.
  exact (Hpred term eq_refl).
Qed.

(**
  [reassoc] right-associates nested [E.HSeq] nodes in both [wp] and [twp] goals.
*)
Local Ltac reassoc :=
  repeat match goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply twp_assoc
  end.

(**
  [step_with] unfolds one statement under [wp] or [twp] while keeping continuations and
  branch bodies hidden, then runs [tac] on the active head step.

  Takes [tac] which is the simplification tactic applied after unfolding the head.
*)
Local Ltac step_with tac :=
  reassoc;
  lazymatch goal with
  | |- GoEffectsExt.wp ?prog ?specs ?panic_ok ?strict ?lvl ?invs
         ?stmt ?post ?ret_post ?env ?heap =>
      let q := fresh "q" in
      let Hq := fresh "Hq" in
      let rr := fresh "rr" in
      let Hrr := fresh "Hrr" in
      refine (hide1 (fun q =>
        GoEffectsExt.wp prog specs panic_ok strict lvl invs stmt q ret_post env heap) post _);
      intros q Hq;
      refine (hide1 (fun rr =>
        GoEffectsExt.wp prog specs panic_ok strict lvl invs stmt q rr env heap) ret_post _);
      intros rr Hrr;
      (lazymatch stmt with
       | E.HSeq (E.HIf ?cond ?then_br ?else_br) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1 (fun r =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HIf cond then_br else_br) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1 (fun bt =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HIf cond bt else_br) r) q rr env heap) then_br _);
           intros bt Ht;
           refine (hide1 (fun be =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HIf cond bt be) r) q rr env heap) else_br _);
           intros be He;
           cbn [GoEffectsExt.wp];
           tac;
           subst bt be r
       | E.HSeq (E.HFor ?cond ?loop_body ?post_stmt) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bb := fresh "bb" in
           let Hb := fresh "Hb" in
           let bp := fresh "bp" in
           let Hp := fresh "Hp" in
           refine (hide1 (fun r =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HFor cond loop_body post_stmt) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1 (fun bb =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HFor cond bb post_stmt) r) q rr env heap) loop_body _);
           intros bb Hb;
           refine (hide1 (fun bp =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq (E.HFor cond bb bp) r) q rr env heap) post_stmt _);
           intros bp Hp;
           cbn [GoEffectsExt.wp];
           subst bb bp r
       | E.HSeq ?head ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           refine (hide1 (fun r =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HSeq head r) q rr env heap) rest _);
           intros r Hr;
           cbn [GoEffectsExt.wp];
           tac;
           subst r
       | E.HIf ?cond ?then_br ?else_br =>
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1 (fun bt =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HIf cond bt else_br) q rr env heap) then_br _);
           intros bt Ht;
           refine (hide1 (fun be =>
             GoEffectsExt.wp prog specs panic_ok strict lvl invs
               (E.HIf cond bt be) q rr env heap) else_br _);
           intros be He;
           cbn [GoEffectsExt.wp];
           tac;
           subst bt be
       | _ =>
           cbn [GoEffectsExt.wp];
           tac
       end);
      subst q rr;
      cbn [GoEffects.on_normal]
  | |- GoEffectsTotal.twp ?prog ?specs ?ranks ?lvl ?bound ?invs ?meas
         ?stmt ?post ?ret_post ?env ?heap =>
      let q := fresh "q" in
      let Hq := fresh "Hq" in
      let rr := fresh "rr" in
      let Hrr := fresh "Hrr" in
      refine (hide1 (fun q =>
        GoEffectsTotal.twp prog specs ranks lvl bound invs meas
          stmt q ret_post env heap) post _);
      intros q Hq;
      refine (hide1 (fun rr =>
        GoEffectsTotal.twp prog specs ranks lvl bound invs meas
          stmt q rr env heap) ret_post _);
      intros rr Hrr;
      (lazymatch stmt with
       | E.HSeq (E.HIf ?cond ?then_br ?else_br) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1 (fun r =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HIf cond then_br else_br) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1 (fun bt =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HIf cond bt else_br) r) q rr env heap) then_br _);
           intros bt Ht;
           refine (hide1 (fun be =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HIf cond bt be) r) q rr env heap) else_br _);
           intros be He;
           cbn [GoEffectsTotal.twp];
           tac;
           subst bt be r
       | E.HSeq (E.HFor ?cond ?loop_body ?post_stmt) ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           let bb := fresh "bb" in
           let Hb := fresh "Hb" in
           let bp := fresh "bp" in
           let Hp := fresh "Hp" in
           refine (hide1 (fun r =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HFor cond loop_body post_stmt) r) q rr env heap) rest _);
           intros r Hr;
           refine (hide1 (fun bb =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HFor cond bb post_stmt) r) q rr env heap) loop_body _);
           intros bb Hb;
           refine (hide1 (fun bp =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq (E.HFor cond bb bp) r) q rr env heap) post_stmt _);
           intros bp Hp;
           cbn [GoEffectsTotal.twp];
           subst bb bp r
       | E.HSeq ?head ?rest =>
           let r := fresh "r" in
           let Hr := fresh "Hr" in
           refine (hide1 (fun r =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HSeq head r) q rr env heap) rest _);
           intros r Hr;
           cbn [GoEffectsTotal.twp];
           tac;
           subst r
       | E.HIf ?cond ?then_br ?else_br =>
           let bt := fresh "bt" in
           let Ht := fresh "Ht" in
           let be := fresh "be" in
           let He := fresh "He" in
           refine (hide1 (fun bt =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HIf cond bt else_br) q rr env heap) then_br _);
           intros bt Ht;
           refine (hide1 (fun be =>
             GoEffectsTotal.twp prog specs ranks lvl bound invs meas
               (E.HIf cond bt be) q rr env heap) else_br _);
           intros be He;
           cbn [GoEffectsTotal.twp];
           tac;
           subst bt be
       | _ =>
           cbn [GoEffectsTotal.twp];
           tac
       end);
      subst q rr;
      cbn [GoEffects.on_normal]
  | |- ?goal =>
      idtac "MLR_STEP_FAIL:" goal;
      fail 1
  end.

(**
  [step1] advances one statement using [scbn].
*)
Local Ltac step1 := step_with scbn.

(**
  [lstep1] advances one statement using [lcbn].
*)
Local Ltac lstep1 := step_with lcbn.

(**
  [hstep1] advances one statement using [hcbn].
*)
Local Ltac hstep1 := step_with hcbn.

(**
  [scall] rewrites a slice-intrinsic lookup lemma and steps using [scbn].

  Takes [lem] which is the intrinsic lookup lemma to rewrite.
*)
Local Ltac scall lem := step_with ltac:(rewrite lem; scbn).

(**
  [lcall] rewrites a slice-intrinsic lookup lemma and steps using [lcbn].

  Takes [lem] which is the intrinsic lookup lemma to rewrite.
*)
Local Ltac lcall lem := step_with ltac:(rewrite lem; lcbn).

(**
  [astep] steps a level-4 assignment using [prim4_asgn], discharging the right-hand side
  with [trhs] and the local assignment with [tlhs].

  Takes [trhs] which evaluates the right-hand side expression.
  Takes [tlhs] which discharges [StringOps4.assign_local].
*)
Local Ltac astep trhs tlhs :=
  step_with ltac:(
    eapply prim4_asgn;
    [ cbv [GoEffectsTotal.top_level]; lia
    | cbn [E.eval_expr Core.eval_bin option_map]; lup; trhs
    | tlhs
    | idtac ]).

(**
  [prep_mlr] extracts all eight entry arguments of [MatchLineageRevision], takes
  ownership of the three lineage slices, and discharges the initial equal-length guard
  checks.

  Takes [Hargs], [Hprep], and [Hpre] which are the entry hypotheses.
  Takes [fh], [ex], [hlo], [hhi], [hcid], [vlo], [vhi], [vcid], [vlo'], [vhi'], [vcid'],
  [n], [Hlen_lo], and [Hlen_cid] which receive the extracted entry values and slice
  length equations.
*)
Local Ltac prep_mlr Hargs Hprep Hpre fh ex hlo hhi hcid vlo vhi vcid vlo' vhi' vcid' n
    Hlen_lo Hlen_cid :=
  let vfh := fresh "vfh" in
  let vex := fresh "vex" in
  let vhlo := fresh "vhlo" in
  let vhhi := fresh "vhhi" in
  let vhcid := fresh "vhcid" in
  let Hfh := fresh "Hfh" in
  let Hex := fresh "Hex" in
  let Hhlo := fresh "Hhlo" in
  let Hhhi := fresh "Hhhi" in
  let Hhcid := fresh "Hhcid" in
  let Hvlo := fresh "Hvlo" in
  let Hvhi := fresh "Hvhi" in
  let Hvcid := fresh "Hvcid" in
  let Hvm := fresh "Hvm" in
  let Hv_hlo := fresh "Hv_hlo" in
  let Hv_hhi := fresh "Hv_hhi" in
  let Hv_hcid := fresh "Hv_hcid" in
  let Hlen_lh := fresh "Hlen_lh" in
  let Hlen_lc := fresh "Hlen_lc" in
  let Hreg_lo := fresh "Hreg_lo" in
  let Hreg_hi := fresh "Hreg_hi" in
  let Hreg_cid := fresh "Hreg_cid" in
  let g1 := fresh "g1" in
  let g2 := fresh "g2" in
  let g3 := fresh "g3" in
  let Hsh_lo := fresh "Hsh_lo" in
  let Hsh_hi := fresh "Hsh_hi" in
  let Hsh_cid := fresh "Hsh_cid" in
  let Hspec_lo := fresh "Hspec_lo" in
  let Hspec_hi := fresh "Hspec_hi" in
  let Hspec_cid := fresh "Hspec_cid" in
  let Hn_lo := fresh "Hn_lo" in
  let Hn_hi := fresh "Hn_hi" in
  let Hlen_hi := fresh "Hlen_hi" in
  let Hlt_n := fresh "Hlt_n" in
  cbn [GoEffects.arg_values] in Hargs;
  destruct (H.lookup "fullHeader" _) as [vfh |] eqn:Hfh; cbn in Hargs; [| discriminate];
  destruct (H.lookup "exactRequired" _) as [vex |] eqn:Hex; cbn in Hargs; [| discriminate];
  destruct (H.lookup "headerFPLo" _) as [vhlo |] eqn:Hhlo; cbn in Hargs; [| discriminate];
  destruct (H.lookup "headerFPHi" _) as [vhhi |] eqn:Hhhi; cbn in Hargs; [| discriminate];
  destruct (H.lookup "headerCompatID" _) as [vhcid |] eqn:Hhcid;
    cbn in Hargs; [| discriminate];
  destruct (H.lookup "fpLo" _) as [vlo |] eqn:Hvlo; cbn in Hargs; [| discriminate];
  destruct (H.lookup "fpHi" _) as [vhi |] eqn:Hvhi; cbn in Hargs; [| discriminate];
  destruct (H.lookup "compatIDs" _) as [vcid |] eqn:Hvcid; cbn in Hargs; [| discriminate];
  injection Hargs as <-;
  unfold E.prepare_function in Hprep;
  cbn [body Sem.mk_func GoEffects.program exported_program E.functions H.lookup
       String.eqb Ascii.eqb Bool.eqb] in Hprep;
  match type of Hprep with
  | context [E.function_metadata_valid ?prog ?fn] =>
      replace (E.function_metadata_valid prog fn) with true in Hprep
        by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  replace (H.values_match [] []) with true in Hprep by reflexivity;
  destruct (H.values_match
    [vfh; vex; vhlo;
     vhhi; vhcid; vlo;
     vhi; vcid]
    [ Memory.Scalar Core.TBool;
      Memory.Scalar Core.TBool;
      Memory.Word Words.Uint64;
      Memory.Word Words.Uint64;
      Memory.Word Words.Uint64;
      Memory.Interface;
      Memory.Interface;
      Memory.Interface ]) eqn:Hvm;
  [| discriminate];
  inversion Hprep; subst; clear Hprep;
  let Hty_fh := fresh "Hty_fh" in
  let Hty_ex := fresh "Hty_ex" in
  let Hty_hlo := fresh "Hty_hlo" in
  let Hty_hhi := fresh "Hty_hhi" in
  let Hty_hcid := fresh "Hty_hcid" in
  let Hty_lo := fresh "Hty_lo" in
  let Hty_hi := fresh "Hty_hi" in
  let Hty_cid := fresh "Hty_cid" in
  change
    ((Memory.typed (Memory.Scalar Core.TBool) vfh &&
      (Memory.typed (Memory.Scalar Core.TBool) vex &&
       (Memory.typed (Memory.Word Words.Uint64) vhlo &&
        (Memory.typed (Memory.Word Words.Uint64) vhhi &&
         (Memory.typed (Memory.Word Words.Uint64) vhcid &&
          (Memory.typed Memory.Interface vlo &&
           (Memory.typed Memory.Interface vhi &&
            (Memory.typed Memory.Interface vcid && true))))))))%bool = true) in Hvm;
  apply andb_prop in Hvm as [Hty_fh Hvm];
  apply andb_prop in Hvm as [Hty_ex Hvm];
  apply andb_prop in Hvm as [Hty_hlo Hvm];
  apply andb_prop in Hvm as [Hty_hhi Hvm];
  apply andb_prop in Hvm as [Hty_hcid Hvm];
  apply andb_prop in Hvm as [Hty_lo Hvm];
  apply andb_prop in Hvm as [Hty_hi Hvm];
  apply andb_prop in Hvm as [Hty_cid _];
  destruct (EntryHeap.typed_bool_inv _ Hty_fh) as [fh ->];
  destruct (EntryHeap.typed_bool_inv _ Hty_ex) as [ex ->];
  destruct (EntryHeap.typed_word_inv _ _ Hty_hlo) as [hlo [-> Hv_hlo]];
  destruct (EntryHeap.typed_word_inv _ _ Hty_hhi) as [hhi [-> Hv_hhi]];
  destruct (EntryHeap.typed_word_inv _ _ Hty_hcid) as [hcid [-> Hv_hcid]];
  destruct Hpre as [_ [[Hlen_lh Hlen_lc] [Hreg_lo [_ [Hreg_hi [_ [Hreg_cid _]]]]]]];
  unfold Sem.vslice_reg, Sem.vword in *;
  rewrite Hvlo in Hreg_lo, Hlen_lh, Hlen_lc;
  rewrite Hvhi in Hreg_hi, Hlen_lh;
  rewrite Hvcid in Hreg_cid, Hlen_lc;
  lcall sc_vown;
  unfold GoEffectsExt.swp5;
  intro g1;
  cbn [SliceOps.eval];
  destruct (vown_spec g1 _ _ Hreg_lo Hty_lo) as (vlo' & -> & Hsh_lo & Hspec_lo);
  lcbn;
  rewrite Hsh_lo;
  lcbn;
  lcall sc_vown;
  unfold GoEffectsExt.swp5;
  intro g2;
  cbn [SliceOps.eval];
  destruct (vown_spec g2 _ _ Hreg_hi Hty_hi) as (vhi' & -> & Hsh_hi & Hspec_hi);
  lcbn;
  rewrite Hsh_hi;
  lcbn;
  lcall sc_vown;
  unfold GoEffectsExt.swp5;
  intro g3;
  cbn [SliceOps.eval];
  destruct (vown_spec g3 _ _ Hreg_cid Hty_cid) as (vcid' & -> & Hsh_cid & Hspec_cid);
  lcbn;
  rewrite Hsh_cid;
  lcbn;
  set (n := SliceOps.vlen vcid) in *;
  assert (Hn_lo : SliceOps.vlen vlo = n) by
    (destruct Hspec_lo as [_ [Hl1 _]], Hspec_cid as [_ [Hl2 _]];
     cbn [z64 Memory.zero] in Hl1, Hl2, Hlen_lh, Hlen_lc;
     lia);
  assert (Hn_hi : SliceOps.vlen vhi = n) by
    (destruct Hspec_hi as [_ [Hl1 _]], Hspec_cid as [_ [Hl2 _]];
     cbn [z64 Memory.zero] in Hl1, Hl2, Hlen_lh, Hlen_lc;
     lia);
  rewrite Hn_lo in Hspec_lo;
  rewrite Hn_hi in Hspec_hi;
  assert (Hlen_lo : SliceOps.len (SliceOps.hdr_raw vlo') = n) by exact (proj1 Hspec_lo);
  assert (Hlen_hi : SliceOps.len (SliceOps.hdr_raw vhi') = n) by exact (proj1 Hspec_hi);
  assert (Hlen_cid : SliceOps.len (SliceOps.hdr_raw vcid') = n) by exact (proj1 Hspec_cid);
  assert (Hlt_n : Z.of_nat n < Core.int64_half) by exact (proj1 (proj2 (proj2 Hspec_lo)));
  lcall sc_len;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite Hlen_lo;
  lcbn;
  lcall sc_len;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite Hlen_hi;
  lcbn;
  lstep1;
  rewrite Z.eqb_refl;
  lcbn;
  lstep1;
  lcall sc_len;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite Hlen_lo;
  lcbn;
  lcall sc_len;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite Hlen_cid;
  lcbn;
  hstep1;
  rewrite Z.eqb_refl;
  hcbn;
  lstep1;
  lstep1;
  lstep1.

(**
  [step_mlr_loop0] symbolically executes one iteration of loop 0 (exact fingerprint
  scan), delegating hit return, compat-ID mismatch return, and loop exit to tactic
  continuations.

  Takes [h0], [hlo0], [hhi0], [hcid0], [vlo0], [vhi0], [vcid0], [n0], and [idx] which
  describe the loop state.
  Takes [Hhlo1], [Hvhlo], [Hhhi1], [Hvhhi], [Hhcid1], [Hvhcid], [Hvlo'], [Hvhi'],
  [Hvcid'], [Hslo], [Hshi], [Hscid], [Ht12], [Hix], and [Ht0] which are the invariant
  hypotheses.
  Takes [Hret_hit], [Hret_miss], and [Hbreak] which close the matching return, mismatch
  return, and loop-break branches.
*)
Local Ltac step_mlr_loop0 h0 hlo0 hhi0 hcid0 vlo0 vhi0 vcid0 n0 idx
    Hhlo1 Hvhlo Hhhi1 Hvhhi Hhcid1 Hvhcid Hvlo' Hvhi' Hvcid'
    Hslo Hshi Hscid Ht12 Hix Ht0 Hret_hit Hret_miss Hbreak :=
  let Hlt0 := fresh "Hlt0" in
  let Ht5 := fresh "Ht5" in
  let Ht6 := fresh "Ht6" in
  let Ht9 := fresh "Ht9" in
  let Ht7 := fresh "Ht7" in
  let Ht8 := fresh "Ht8" in
  let Ht10 := fresh "Ht10" in
  let Ht11 := fresh "Ht11" in
  let Hllo0 := fresh "Hllo0" in
  let Hlc0 := fresh "Hlc0" in
  let Hltn0 := fresh "Hltn0" in
  let Hvglo := fresh "Hvglo" in
  let Hvghi := fresh "Hvghi" in
  let Hvgcid := fresh "Hvgcid" in
  let g_lo := fresh "g_lo" in
  let Hwlo := fresh "Hwlo" in
  let Heqlo := fresh "Heqlo" in
  let g_hi := fresh "g_hi" in
  let Hwhi := fresh "Hwhi" in
  let Heqhi := fresh "Heqhi" in
  let g_cid := fresh "g_cid" in
  let Hwcid := fresh "Hwcid" in
  let Heqcid := fresh "Heqcid" in
  cbn [E.eval_expr];
  step_with ltac:(scbn; rewrite Hix, Ht12; scbn);
  destruct (idx <? Z.of_nat n0) eqn:Hlt0;
  [| apply Z.ltb_ge in Hlt0; step1; Hbreak];
  apply Z.ltb_lt in Hlt0;
  destruct Ht0 as (Ht5 & Ht6 & Ht9 & Ht7 & Ht8 & Ht10 & Ht11);
  pose proof Hslo as (_ & Hllo0 & Hltn0 & Hvglo);
  pose proof Hshi as (_ & _ & _ & Hvghi);
  pose proof Hscid as (_ & Hlc0 & _ & Hvgcid);
  step_with ltac:(
    rewrite sc_vget; scbn; rewrite Hvlo', Hix;
    unfold GoEffectsExt.swp5; intro g_lo; cbn [SliceOps.eval];
    destruct (Hvglo g_lo idx ltac:(lia)) as [-> Hwlo]; scbn;
    rewrite (asgn_u64 "#t5" _) by first [exact Ht5 | exact Hwlo]; scbn);
  step_with ltac:(
    scbn;
    lup;
    rewrite Hhlo1;
    scbn;
    rewrite (cmp_u64 _ _ Hvhlo Hwlo);
    scbn;
    rewrite (asgn_b1 "#t6" _) by (lup; exact Ht6);
    scbn);
  astep ltac:(reflexivity) ltac:(apply asgn_b2; lup; exact Ht9);
  step_with ltac:(scbn; lup; scbn);
  destruct (hlo0 =? RSE.index (GoSlices.vword_of h0 (Some vlo0) z64) idx) eqn:Heqlo;
  [ apply Z.eqb_eq in Heqlo;
    step_with ltac:(
      rewrite sc_vget;
      scbn;
      lup;
      scbn;
      rewrite Hvhi', Hix;
      unfold GoEffectsExt.swp5;
      intro g_hi;
      cbn [SliceOps.eval];
      destruct (Hvghi g_hi idx ltac:(lia)) as [-> Hwhi];
      scbn;
      rewrite (asgn_u64 "#t7" _) by first [lup; exact Ht7 | exact Hwhi];
      scbn);
    step_with ltac:(
      scbn;
      lup;
      scbn;
      rewrite Hhhi1;
      scbn;
      rewrite (cmp_u64 _ _ Hvhhi Hwhi);
      scbn;
      rewrite (asgn_b1 "#t8" _) by (lup; exact Ht8);
      scbn);
    astep ltac:(reflexivity)
      ltac:(apply asgn_b2;
            lup;
            eexists;
            reflexivity);
    step_with ltac:(scbn; lup; scbn);
    destruct (hhi0 =? RSE.index (GoSlices.vword_of h0 (Some vhi0) z64) idx) eqn:Heqhi;
    [ apply Z.eqb_eq in Heqhi;
      step_with ltac:(
        rewrite sc_vget;
        scbn;
        lup;
        scbn;
        rewrite Hvcid', Hix;
        unfold GoEffectsExt.swp5;
        intro g_cid;
        cbn [SliceOps.eval];
        destruct (Hvgcid g_cid idx ltac:(lia)) as [-> Hwcid];
        scbn;
        rewrite (asgn_u64 "#t10" _) by first [lup; exact Ht10 | exact Hwcid];
        scbn);
      step_with ltac:(
        scbn;
        lup;
        scbn;
        rewrite Hhcid1;
        scbn;
        rewrite (cmp_u64 _ _ Hvhcid Hwcid);
        scbn;
        rewrite (asgn_b1 "#t11" _) by (lup; exact Ht11);
        scbn);
      step_with ltac:(scbn; lup; scbn);
      destruct (hcid0 =? RSE.index (GoSlices.vword_of h0 (Some vcid0) z64) idx)
        eqn:Heqcid;
      [ apply Z.eqb_eq in Heqcid; step1; Hret_hit
      | apply Z.eqb_neq in Heqcid; step1; Hret_miss ]
    | apply Z.eqb_neq in Heqhi; step1 ]
  | apply Z.eqb_neq in Heqlo;
    step1;
    step_with ltac:(scbn; lup; scbn);
    step1 ];
  astep
    ltac:(rewrite Hix;
          cbn [Core.eval_bin option_map];
          rewrite (Core.normalize64_identity (idx + 1)) by
            (unfold Core.signed64, Core.int64_half in *; lia);
          reflexivity)
    ltac:(apply asgn_i; lup; exists idx; exact Hix).

(**
  [step_mlr_loop1] symbolically executes one iteration of loop 1 (compatibility-ID
  fallback scan), delegating hit return and loop exit to tactic continuations.

  Takes [h0], [hcid0], [vcid0], [n1], and [idx1] which describe the loop state.
  Takes [Hhcid1], [Hvhcid], [Hvcid'], [Hscid], [Ht15], [Hix1], [Ht13], and [Ht14] which
  are the invariant hypotheses.
  Takes [Hwcid] which receives the validity proof of the read [compatIDs] word.
  Takes [Hret_hit] and [Hbreak] which close the matching return and break branches.
*)
Local Ltac step_mlr_loop1 h0 hcid0 vcid0 n1 idx1
    Hhcid1 Hvhcid Hvcid' Hscid Ht15 Hix1 Ht13 Ht14 Hwcid Hret_hit Hbreak :=
  let Hlt1 := fresh "Hlt1" in
  let Hlc1 := fresh "Hlc1" in
  let Hltn1 := fresh "Hltn1" in
  let Hvgcid := fresh "Hvgcid" in
  let g_c1 := fresh "g_c1" in
  let Heqcid := fresh "Heqcid" in
  cbn [E.eval_expr];
  step_with ltac:(scbn; rewrite Hix1, Ht15; scbn);
  destruct (idx1 <? Z.of_nat n1) eqn:Hlt1;
  [| apply Z.ltb_ge in Hlt1; step1; Hbreak];
  apply Z.ltb_lt in Hlt1;
  pose proof Hscid as (_ & Hlc1 & Hltn1 & Hvgcid);
  step_with ltac:(
    rewrite sc_vget; scbn; rewrite Hvcid', Hix1;
    unfold GoEffectsExt.swp5; intro g_c1; cbn [SliceOps.eval];
    destruct (Hvgcid g_c1 idx1 ltac:(lia)) as [-> Hwcid]; scbn;
    rewrite (asgn_u64 "#t13" _) by first [exact Ht13 | exact Hwcid]; scbn);
  step_with ltac:(
    scbn;
    lup;
    rewrite Hhcid1;
    scbn;
    rewrite (cmp_u64 _ _ Hvhcid Hwcid);
    scbn;
    rewrite (asgn_b1 "#t14" _) by (lup; exact Ht14);
    scbn);
  step_with ltac:(scbn; lup; scbn);
  destruct (hcid0 =? RSE.index (GoSlices.vword_of h0 (Some vcid0) z64) idx1)
    eqn:Heqcid;
  [step1; Hret_hit | step1];
  astep
    ltac:(rewrite Hix1;
          cbn [Core.eval_bin option_map];
          rewrite (Core.normalize64_identity (idx1 + 1)) by
            (unfold Core.signed64, Core.int64_half in *; lia);
          reflexivity)
    ltac:(apply asgn_i; lup; exists idx1; exact Hix1).

(**
  [fast_inv] discharges routine conjunctions, equalities, and linear inequalities when
  reconstructing loop invariants.
*)
Local Ltac fast_inv :=
  repeat
    (first
      [ assumption
      | reflexivity
      | match goal with
        | |- (_ <= _)%Z => lia
        | |- (_ < _)%Z => lia
        | |- _ /\ _ => split
        end ]).

(**
  [step_enter_loop1] steps through the initialisation prelude of loop 1 and proves its
  entry invariant [mlr_inv1].

  Takes [fh], [ex], [hlo], [hhi], [hcid], [vlo], [vhi], [vcid], [vcid'], and [n] which
  are the loop-entry values.
  Takes [Hlen_cid], [Hhcid1], [Hvcid1], [Ht15n], [Hix1n], [Ht13n], and [Ht14n] which are
  the length, lookup, and freshness hypotheses.
*)
Local Ltac step_enter_loop1 fh ex hlo hhi hcid vlo vhi vcid vcid' n
    Hlen_cid Hhcid1 Hvcid1 Ht15n Hix1n Ht13n Ht14n :=
  step_with ltac:(
    rewrite sc_len; scbn; rewrite Hvcid1;
    unfold GoEffectsExt.swp5; intro; cbn [SliceOps.eval];
    rewrite Hlen_cid; scbn;
    rewrite (asgn_fresh "#t15" _ _ Ht15n); scbn);
  astep ltac:(reflexivity) ltac:(apply asgn_fresh; lup; exact Hix1n);
  astep ltac:(reflexivity) ltac:(apply asgn_fresh; lup; exact Ht13n);
  astep ltac:(reflexivity) ltac:(apply asgn_fresh; lup; exact Ht14n);
  step1;
  cbn [GoEffects.inv_lookup GoEffectsTotal.meas_lookup mlr_meas
       String.eqb Ascii.eqb Bool.eqb];
  reduce_ifs;
  split;
  [ try match goal with |- exists (_ : Memory.heap), _ => eexists end;
    split;
    [ reflexivity
    | exists fh, ex, hlo, hhi, hcid, vlo, vhi, vcid, vcid', n, 0;
      fast_inv;
      [ lup; exact Hhcid1
      | lup; exact Hvcid1
      | lup; reflexivity
      | lup; reflexivity
      | eexists; lup; split; reflexivity
      | eexists; lup; reflexivity ] ]
  |].

(**
  [step_enter_loop0] steps through the initialisation prelude of loop 0 and proves its
  entry invariant [mlr_inv0].

  Takes [ex], [hlo], [hhi], [hcid], [vlo], [vhi], [vcid], [vlo'], [vhi'], [vcid'], and
  [n] which are the loop-entry values.
  Takes [Hlen_lo] which is the length equation for [vlo'].
*)
Local Ltac step_enter_loop0 ex hlo hhi hcid vlo vhi vcid vlo' vhi' vcid' n Hlen_lo :=
  lcall sc_len;
  unfold GoEffectsExt.swp5;
  intro;
  cbn [SliceOps.eval];
  rewrite Hlen_lo;
  lcbn;
  do 8 lstep1;
  step1;
  cbn [GoEffects.inv_lookup GoEffectsTotal.meas_lookup mlr_meas];
  reduce_ifs;
  split;
  [ try match goal with |- exists (_ : Memory.heap), _ => eexists end;
    split;
    [ reflexivity
    | exists ex, hlo, hhi, hcid, vlo, vhi, vcid, vlo', vhi', vcid', n, 0;
      fast_inv;
      try (let jj := fresh "jj" in let Hjj := fresh "Hjj" in intros jj Hjj; lia);
      unfold mlr_t0;
      repeat match goal with |- _ /\ _ => split end;
      eexists;
      first [reflexivity | split; reflexivity] ]
  |].

(**
  [close_mlr_ret] discharges any return point of [MatchLineageRevision] against
  [mlr_post] via the implication hypothesis [Himp].

  Takes [Himp] which lifts [mlr_post] into the target postcondition.
*)
Local Ltac close_mlr_ret Himp :=
  try lup;
  repeat match goal with
  | H : H.lookup "index" _ = Some _ |- context [H.lookup "index" _] =>
      rewrite H
  | H : H.lookup "index#1" _ = Some _ |- context [H.lookup "index#1" _] =>
      rewrite H
  end;
  cbv iota;
  cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post EntryHeap.with_entry
       GoEffects.entry body Sem.mk_func String.eqb Ascii.eqb Bool.eqb];
  split;
  [ first
      [ reflexivity
      | cbn [H.values_match Memory.typed];
        apply andb_true_iff;
        split; [apply sv64; unfold Core.int64_half in *; lia | reflexivity] ]
  |];
  apply Himp;
  unfold mlr_post, Sem.vword;
  rewrite res_int;
  split;
  [ reflexivity
  | split;
    [ split;
      [ lia
      | match goal with
        | H : H.lookup "compatIDs" ?aa = Some _ |- context [H.lookup "compatIDs" ?aa] =>
            rewrite H
        end;
        lia ]
    |] ];
  let fh' := fresh "fh'" in
  let ex' := fresh "ex'" in
  let hlo' := fresh "hlo'" in
  let hhi' := fresh "hhi'" in
  let hcid' := fresh "hcid'" in
  let Efh := fresh "Efh" in
  let Eex := fresh "Eex" in
  let Ehlo := fresh "Ehlo" in
  let Ehhi := fresh "Ehhi" in
  let Ehcid := fresh "Ehcid" in
  intros fh' ex' hlo' hhi' hcid' Efh Eex Ehlo Ehhi Ehcid;
  repeat match goal with
  | H : H.lookup ?key ?aa = Some _, E : H.lookup ?key ?aa = Some _ |- _ =>
      match E with
      | Efh => idtac
      | Eex => idtac
      | Ehlo => idtac
      | Ehhi => idtac
      | Ehcid => idtac
      end;
      rewrite H in E;
      injection E as <-
  end;
  repeat match goal with
  | H : H.lookup ?key ?aa = Some _ |- context [H.lookup ?key ?aa] =>
      rewrite H
  end;
  let Hft := fresh "Hft" in
  let idx := fresh "idx" in
  let Hidx := fresh "Hidx" in
  let Hli := fresh "Hli" in
  let Hhi := fresh "Hhi" in
  let Hmin := fresh "Hmin" in
  let Hci := fresh "Hci" in
  let Hxt := fresh "Hxt" in
  let Hnone := fresh "Hnone" in
  split;
  [ intros Hft idx Hidx Hli Hhi Hmin;
    split;
    intros Hci;
    try discriminate;
    try reflexivity;
    match goal with
    | Hno : forall j, 0 <= j < ?ix -> _ |- _ =>
        first
          [ exfalso; eapply (Hno idx); [lia | split; eassumption]
          | assert (Hord : idx < ix \/ idx = ix \/ ix < idx) by lia;
            destruct Hord as [? | [<- | ?]];
            [ exfalso; eapply (Hno idx); [lia | split; eassumption]
            | first [reflexivity | congruence]
            | exfalso; eapply (Hmin ix); [lia | split; eassumption] ] ]
    end
  | intros Hft Hxt Hnone;
    try discriminate;
    try reflexivity;
    match goal with
    | Hno : forall j, 0 <= j < ?ix -> _ |- _ =>
        exfalso; eapply (Hnone ix); [lia | split; eassumption]
    end ].

(**
  [close_inv0] re-establishes [mlr_inv0] at the end of a non-matching iteration of loop
  0 with incremented counter [idx + 1].

  Takes [ex0], [hlo0], [hhi0], [hcid0], [vlo0], [vhi0], [vcid0], [vlo0'], [vhi0'],
  [vcid0'], [n0], and [idx] which are the loop-state values.
  Takes [Hex1], [Hhlo1], [Hhhi1], [Hhcid1], [Hvlo'], [Hvhi'], [Hvcid'], [Ht12], [Hno],
  [Ht15n], [Hix1n], [Ht13n], and [Ht14n] which are the preserved hypotheses.
*)
Local Ltac close_inv0 ex0 hlo0 hhi0 hcid0 vlo0 vhi0 vcid0 vlo0' vhi0' vcid0' n0 idx
    Hex1 Hhlo1 Hhhi1 Hhcid1 Hvlo' Hvhi' Hvcid' Ht12 Hno Ht15n Hix1n Ht13n Ht14n :=
  try match goal with |- exists (_ : Memory.heap), _ => eexists end;
  split;
  [ reflexivity
  | exists ex0, hlo0, hhi0, hcid0, vlo0, vhi0, vcid0, vlo0', vhi0', vcid0', n0, (idx + 1);
    fast_inv;
    [ lup; exact Hex1
    | lup; exact Hhlo1
    | lup; exact Hhhi1
    | lup; exact Hhcid1
    | lup; exact Hvlo'
    | lup; exact Hvhi'
    | lup; exact Hvcid'
    | lup; exact Ht12
    | lup; reflexivity
    | intros j Hj [El Eh];
      destruct (Z.eq_dec j idx) as [-> | ?];
      [ congruence
      | eapply (Hno j); [lia | split; eassumption] ]
    | unfold mlr_t0;
      repeat match goal with |- _ /\ _ => split end;
      lup;
      first [assumption | eexists; split; [reflexivity | assumption] | eexists; reflexivity]
    | lup; exact Ht15n
    | lup; exact Hix1n
    | lup; exact Ht13n
    | lup; exact Ht14n ] ].

(**
  [mlr_vc] proves the parameterised program verification condition for
  [MatchLineageRevision], serving functional correctness, stuck freedom, and panic
  freedom.

  Takes [panic_ok] ([Prop]) which is the obligation on panic paths.
  Takes [post_pred] ([Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop])
  which is any postcondition implied by [mlr_post].
*)
Local Lemma mlr_vc
    (panic_ok : Prop)
    (post_pred : Sem.args -> Memory.heap -> Sem.result -> Memory.heap -> Prop) :
  (forall args heap result post_heap,
    mlr_post args heap result post_heap -> post_pred args heap result post_heap) ->
  GoEffectsExt.program_vc_h
    (GoEffects.program body)
    (EntryHeap.with_entry body mlr_pre post_pred rh_specs)
    panic_ok true 5 mlr_invs
    (E.functions (GoEffects.program body)).
Proof.
  intros Himp.
  cbn [GoEffectsExt.program_vc_h GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsExt.fn_vc_h, mlr_invs.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb].
  split; [reflexivity |].
  intros args arg_vals init_env Hargs Hprep heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let fh := fresh "fh" in
  let ex := fresh "ex" in
  let hlo := fresh "hlo" in
  let hhi := fresh "hhi" in
  let hcid := fresh "hcid" in
  let vlo := fresh "vlo" in
  let vhi := fresh "vhi" in
  let vcid := fresh "vcid" in
  let vlo' := fresh "vlo'" in
  let vhi' := fresh "vhi'" in
  let vcid' := fresh "vcid'" in
  let n := fresh "n" in
  let Hlen_lo := fresh "Hlen_lo" in
  let Hlen_cid := fresh "Hlen_cid" in
  prep_mlr Hargs Hprep Hpre fh ex hlo hhi hcid vlo vhi vcid vlo' vhi' vcid' n
    Hlen_lo Hlen_cid;
  let Henter1 := fresh "Henter1" in
  match goal with
  | |- if fh then
         GoEffectsExt.wp ?p ?sp ?Pn0 ?st ?lv ?iv _
           (GoEffects.Posts (GoEffectsExt.wp _ _ _ _ _ _ ?s_tail ?Q ?R) _ _) _ _ _
       else _ =>
      assert (Henter1 :
        forall rho1 vcid1',
          vget_spec heap vcid vcid1' n ->
          H.lookup "headerCompatID" rho1 =
            Some (Memory.WordValue (Words.Word Words.Uint64 hcid)) ->
          H.lookup "compatIDs" rho1 = Some vcid1' ->
          H.lookup "#t15" rho1 = None ->
          H.lookup "index#1" rho1 = None ->
          H.lookup "#t13" rho1 = None ->
          H.lookup "#t14" rho1 = None ->
          (fh = false \/
           (ex = false /\
            forall j,
              0 <= j < Z.of_nat n ->
              ~ (hlo = RSE.index (GoSlices.vword_of heap (Some vlo) z64) j /\
                 hhi = RSE.index (GoSlices.vword_of heap (Some vhi) z64) j))) ->
          GoEffectsExt.wp p sp Pn0 st lv iv s_tail Q R rho1 heap)
  end.
  - intros rho1 vcid1' Hspec_cid1 Hhcid1 Hvcid1 Ht15n Hix1n Ht13n Ht14n Hgate.
    assert (Hlen_cid1 : SliceOps.len (SliceOps.hdr_raw vcid1') = n)
      by exact (proj1 Hspec_cid1).
    step_enter_loop1 fh ex hlo hhi hcid vlo vhi vcid vcid1' n
      Hlen_cid1 Hhcid1 Hvcid1 Ht15n Hix1n Ht13n Ht14n.
    intros rho2 h2
      (Heqh2 & fh0 & ex0 & hlo0 & hhi0 & hcid0 & vlo0 & vhi0 & vcid0 & vcid0' &
       n1 & idx1 & Hfh0 & Hex0 & Hhlo0 & Hhhi0 & Hhcid0 & Hhcid1' & Hvhcid &
       Hvlo0 & Hvhi0 & Hvcid0 & Hvcid' & Hscid & Ht15 & Hix1 & Hrng1 &
       Hgate1 & Ht13 & Ht14) _.
    subst h2.
    injection Hfh0 as <-.
    injection Hex0 as <-.
    injection Hhlo0 as <-.
    injection Hhhi0 as <-.
    injection Hhcid0 as <-.
    injection Hvlo0 as <-.
    injection Hvhi0 as <-.
    injection Hvcid0 as <-.
    let Hwcid := fresh "Hwcid" in
    step_mlr_loop1 heap hcid vcid n1 idx1 Hhcid1' Hvhcid Hvcid' Hscid Ht15 Hix1
      Ht13 Ht14 Hwcid
      ltac:(destruct Hgate1 as [-> | [-> Hno]]; close_mlr_ret Himp)
      ltac:(cbn [GoEffects.on_break];
            step1;
            destruct Hscid as [_ [Hlc _]];
            destruct Hgate1 as [-> | [-> Hno]];
            close_mlr_ret Himp);
    split;
    [ reflexivity
    | exists fh, ex, hlo, hhi, hcid, vlo, vhi, vcid, vcid0', n1, (idx1 + 1);
      fast_inv;
      [ lup; exact Hhcid1'
      | lup; exact Hvcid'
      | lup; exact Ht15
      | lup; reflexivity
      | eexists; lup; split; [reflexivity | exact Hwcid]
      | eexists; lup; reflexivity ] ].
  - destruct fh.
    + step_enter_loop0 ex hlo hhi hcid vlo vhi vcid vlo' vhi' vcid' n Hlen_lo.
      intros rho1 h1
        (Heqh1 & ex0 & hlo0 & hhi0 & hcid0 & vlo0 & vhi0 & vcid0 & vlo0' & vhi0' &
         vcid0' & n0 & idx & Hfh0 & Hex0 & Hex1 & Hhlo0 & Hhlo1 & Hvhlo & Hhhi0 &
         Hhhi1 & Hvhhi & Hhcid0 & Hhcid1 & Hvhcid & Hvlo0 & Hvhi0 & Hvcid0 &
         Hvlo' & Hvhi' & Hvcid' & Hslo & Hshi & Hscid & Ht12 & Hix & Hrng & Hno &
         Ht0 & Ht15n & Hix1n & Ht13n & Ht14n) _.
      subst h1.
      injection Hex0 as <-.
      injection Hhlo0 as <-.
      injection Hhhi0 as <-.
      injection Hhcid0 as <-.
      injection Hvlo0 as <-.
      injection Hvhi0 as <-.
      injection Hvcid0 as <-.
      step_mlr_loop0 heap hlo hhi hcid vlo vhi vcid n0 idx
        Hhlo1 Hvhlo Hhhi1 Hvhhi Hhcid1 Hvhcid Hvlo' Hvhi' Hvcid'
        Hslo Hshi Hscid Ht12 Hix Ht0
        ltac:(close_mlr_ret Himp)
        ltac:(close_mlr_ret Himp)
        ltac:(cbn [GoEffects.on_break];
              step1;
              rewrite Hex1;
              cbv iota;
              destruct ex;
              cbv iota;
              [ step1; destruct Hscid as [_ [Hlc _]]; close_mlr_ret Himp
              | step1;
                assert (Hn_eq : n0 = n) by
                  (destruct Hslo as [_ [Hll1 _]];
                   match goal with
                   | Hs : vget_spec heap vlo vlo' n |- _ => destruct Hs as [_ [Hll2 _]]
                   end;
                   lia);
                subst n0;
                eapply Henter1;
                [ exact Hscid
                | exact Hhcid1
                | exact Hvcid'
                | exact Ht15n
                | exact Hix1n
                | exact Ht13n
                | exact Ht14n
                | right;
                  split;
                  [ reflexivity
                  | intros j Hj; apply (Hno j); lia ] ] ]);
      close_inv0 ex hlo hhi hcid vlo vhi vcid vlo0' vhi0' vcid0' n0 idx
        Hex1 Hhlo1 Hhhi1 Hhcid1 Hvlo' Hvhi' Hvcid' Ht12 Hno Ht15n Hix1n Ht13n Ht14n.
    + lstep1.
      eapply Henter1; try reflexivity; try eassumption.
      left.
      reflexivity.
Qed.

(**
  [mlr_term] proves termination ([goal_2]) for [MatchLineageRevision] using the
  decreasing loop measures [mlr_meas].
*)
Local Lemma mlr_term : goal_2.
Proof.
  unfold goal_2.
  apply (GoEffectsTotal.terminates_from_heap_of_tvc body _ rh_specs
    mlr_tinvs mlr_meas mlr_ranks).
  cbn [GoEffectsTotal.tprogram_vc GoEffects.program exported_program E.functions].
  split; [| exact I].
  unfold GoEffectsTotal.tfn_vc, mlr_tinvs, mlr_meas, mlr_ranks.
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb
       GoEffectsTotal.rank_level GoEffectsTotal.rank_measure].
  split; [reflexivity |].
  intros args arg_vals init_env Hargs Hprep heap Hpre.
  unfold EntryHeap.with_entry in Hpre.
  cbn [GoEffects.spec_pre GoEffects.entry body Sem.mk_func
       String.eqb Ascii.eqb Bool.eqb] in Hpre.
  let fh := fresh "fh" in
  let ex := fresh "ex" in
  let hlo := fresh "hlo" in
  let hhi := fresh "hhi" in
  let hcid := fresh "hcid" in
  let vlo := fresh "vlo" in
  let vhi := fresh "vhi" in
  let vcid := fresh "vcid" in
  let vlo' := fresh "vlo'" in
  let vhi' := fresh "vhi'" in
  let vcid' := fresh "vcid'" in
  let n := fresh "n" in
  let Hlen_lo := fresh "Hlen_lo" in
  let Hlen_cid := fresh "Hlen_cid" in
  prep_mlr Hargs Hprep Hpre fh ex hlo hhi hcid vlo vhi vcid vlo' vhi' vcid' n
    Hlen_lo Hlen_cid;
  let Henter1 := fresh "Henter1" in
  match goal with
  | |- if fh then
         GoEffectsTotal.twp ?p ?sp ?rk ?lv ?bd ?iv ?ms _
           (GoEffects.Posts (GoEffectsTotal.twp _ _ _ _ _ _ _ ?s_tail ?Q ?R) _ _) _ _ _
       else _ =>
      assert (Henter1 :
        forall rho1 h1' n' vcid1',
          vget_spec h1' vcid vcid1' n' ->
          H.lookup "headerCompatID" rho1 =
            Some (Memory.WordValue (Words.Word Words.Uint64 hcid)) ->
          H.lookup "compatIDs" rho1 = Some vcid1' ->
          H.lookup "#t15" rho1 = None ->
          H.lookup "index#1" rho1 = None ->
          H.lookup "#t13" rho1 = None ->
          H.lookup "#t14" rho1 = None ->
          (fh = false \/
           (ex = false /\
            forall j,
              0 <= j < Z.of_nat n' ->
              ~ (hlo = RSE.index (GoSlices.vword_of h1' (Some vlo) z64) j /\
                 hhi = RSE.index (GoSlices.vword_of h1' (Some vhi) z64) j))) ->
          GoEffectsTotal.twp p sp rk lv bd iv ms s_tail Q R rho1 h1')
  end.
  - intros rho1 h1' n' vcid1' Hspec_cid1 Hhcid1 Hvcid1 Ht15n Hix1n Ht13n Ht14n Hgate.
    assert (Hlen_cid1 : SliceOps.len (SliceOps.hdr_raw vcid1') = n')
      by exact (proj1 Hspec_cid1).
    step_enter_loop1 fh ex hlo hhi hcid vlo vhi vcid vcid1' n'
      Hlen_cid1 Hhcid1 Hvcid1 Ht15n Hix1n Ht13n Ht14n.
    intros rho2 h2
      (h0_ & Heqh2 & fh0 & ex0 & hlo0 & hhi0 & hcid0 & vlo0 & vhi0 & vcid0 &
       vcid0' & n1 & idx1 & Hfh0 & Hex0 & Hhlo0 & Hhhi0 & Hhcid0 & Hhcid1' &
       Hvhcid & Hvlo0 & Hvhi0 & Hvcid0 & Hvcid' & Hscid & Ht15 & Hix1 & Hrng1 &
       Hgate1 & Ht13 & Ht14) _.
    subst h2.
    injection Hfh0 as <-.
    injection Hex0 as <-.
    injection Hhlo0 as <-.
    injection Hhhi0 as <-.
    injection Hhcid0 as <-.
    injection Hvlo0 as <-.
    injection Hvhi0 as <-.
    injection Hvcid0 as <-.
    split; [rewrite (lint_v _ _ _ Ht15), (lint_v _ _ _ Hix1); lia |].
    let Hwcid := fresh "Hwcid" in
    step_mlr_loop1 h0_ hcid vcid n1 idx1 Hhcid1' Hvhcid Hvcid' Hscid Ht15 Hix1
      Ht13 Ht14 Hwcid
      ltac:(try exact I;
            match goal with |- match ?e with _ => _ end => destruct e; exact I end)
      ltac:(cbn [GoEffects.on_break]; step1; try exact I;
            match goal with |- match ?e with _ => _ end => destruct e; exact I end);
    split;
    [ exists h0_;
      split;
      [ reflexivity
      | exists fh, ex, hlo, hhi, hcid, vlo, vhi, vcid, vcid0', n1, (idx1 + 1);
        fast_inv;
        [ lup; exact Hhcid1'
        | lup; exact Hvcid'
        | lup; exact Ht15
        | lup; reflexivity
        | eexists; lup; split; [reflexivity | exact Hwcid]
        | eexists; lup; reflexivity ] ]
    | rewrite (lint_v _ "#t15" (Z.of_nat n1)) by (lup; exact Ht15);
      rewrite (lint_v _ "#t15" _ Ht15), (lint_v _ "index#1" idx1 Hix1);
      rewrite (lint_v _ "index#1" (idx1 + 1)) by (lup; reflexivity);
      lia ].
  - destruct fh.
    + step_enter_loop0 ex hlo hhi hcid vlo vhi vcid vlo' vhi' vcid' n Hlen_lo.
      intros rho1 h1
        (h0_ & Heqh1 & ex0 & hlo0 & hhi0 & hcid0 & vlo0 & vhi0 & vcid0 & vlo0' &
         vhi0' & vcid0' & n0 & idx & Hfh0 & Hex0 & Hex1 & Hhlo0 & Hhlo1 & Hvhlo &
         Hhhi0 & Hhhi1 & Hvhhi & Hhcid0 & Hhcid1 & Hvhcid & Hvlo0 & Hvhi0 &
         Hvcid0 & Hvlo' & Hvhi' & Hvcid' & Hslo & Hshi & Hscid & Ht12 & Hix &
         Hrng & Hno & Ht0 & Ht15n & Hix1n & Ht13n & Ht14n) _.
      subst h1.
      injection Hex0 as <-.
      injection Hhlo0 as <-.
      injection Hhhi0 as <-.
      injection Hhcid0 as <-.
      injection Hvlo0 as <-.
      injection Hvhi0 as <-.
      injection Hvcid0 as <-.
      split; [rewrite (lint_v _ _ _ Ht12), (lint_v _ _ _ Hix); lia |].
      step_mlr_loop0 h0_ hlo hhi hcid vlo vhi vcid n0 idx
        Hhlo1 Hvhlo Hhhi1 Hvhhi Hhcid1 Hvhcid Hvlo' Hvhi' Hvcid'
        Hslo Hshi Hscid Ht12 Hix Ht0
        ltac:(try exact I;
              match goal with |- match ?e with _ => _ end => destruct e; exact I end)
        ltac:(try exact I;
              match goal with |- match ?e with _ => _ end => destruct e; exact I end)
        ltac:(cbn [GoEffects.on_break];
              step1;
              rewrite Hex1;
              cbv iota;
              destruct ex;
              cbv iota;
              [ step1; try exact I;
                match goal with |- match ?e with _ => _ end => destruct e; exact I end
              | step1;
                eapply Henter1;
                [ exact Hscid
                | exact Hhcid1
                | exact Hvcid'
                | exact Ht15n
                | exact Hix1n
                | exact Ht13n
                | exact Ht14n
                | right;
                  split;
                  [ reflexivity
                  | intros j Hj; apply (Hno j); lia ] ] ]);
      (split;
       [ close_inv0 ex hlo hhi hcid vlo vhi vcid vlo0' vhi0' vcid0' n0 idx
           Hex1 Hhlo1 Hhhi1 Hhcid1 Hvlo' Hvhi' Hvcid' Ht12 Hno Ht15n Hix1n Ht13n Ht14n
       | rewrite (lint_v _ "#t12" (Z.of_nat n0)) by (lup; exact Ht12);
         rewrite (lint_v _ "#t12" _ Ht12), (lint_v _ "index" idx Hix);
         rewrite (lint_v _ "index" (idx + 1)) by (lup; reflexivity);
         lia ]).
    + lstep1.
      eapply Henter1; try reflexivity; try eassumption.
      left.
      reflexivity.
Qed.

(**
  [mlr_both] packages the full Hoare contract [mlr_pre]/[mlr_post] together with stuck
  freedom so downstream anti-downgrade and strict-gate proofs can reuse it.
*)
Lemma mlr_both :
  (forall args heap result post_heap,
    mlr_pre args heap ->
    EntryHeap.returns body args heap result post_heap ->
    mlr_post args heap result post_heap) /\
  nostuck_goal.
Proof.
  exact (EntryHeap.contract_nostuck body mlr_pre mlr_post rh_specs mlr_invs body_wf
    (mlr_vc True mlr_post (fun _ _ _ _ Hpost => Hpost))).
Qed.

(**
  [MatchLineageRevision_contract] proves the return bounds, panic freedom, and
  termination of [MatchLineageRevision].
*)
Theorem MatchLineageRevision_contract : subject_goal.
Proof.
  destruct mlr_both as [Hhoare _].
  unfold subject_goal.
  split.
  - intros args heap result post_heap Hpre Hret.
    destruct (Hhoare args heap result post_heap Hpre Hret) as [Hheap [Hbound _]].
    rewrite Hheap.
    exact Hbound.
  - split.
    + exact (EntryHeap.nopanic_of_vc body mlr_pre rh_specs mlr_invs true
        (mlr_vc False _ (fun _ _ _ _ _ => I))).
    + exact mlr_term.
Qed.

(**
  [MatchLineageRevision_contract_nostuck] proves that [MatchLineageRevision] never gets
  stuck under its contract preconditions.
*)
Theorem MatchLineageRevision_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 mlr_both).
Qed.
