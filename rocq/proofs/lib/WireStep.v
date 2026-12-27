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
From RocqHopper.Spec Require Import RSE Tactics.
From RocqHopper.Profiles.Go Require Import GoStrings3.
From RocqHopper.Profiles.Go Require InterfaceNull.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll.
Import ListNotations.
Open Scope Z_scope.

(**
  [land_bound16] proves that masking a non-negative integer with [65535] produces a
  value in the unsigned 16-bit range.

  Takes [value] ([Z]) which is the non-negative integer being masked.
*)
Lemma land_bound16 (value : Z) :
  0 <= value ->
  0 <= Z.land value 65535 < 65536.
Proof.
  intros Hnonneg.
  change 65535 with (Z.ones 16).
  rewrite Z.land_ones by lia.
  change (2 ^ 16) with 65536.
  apply Z.mod_pos_bound.
  lia.
Qed.

(**
  [swar_byte_non_bool_iff] proves that masking a single byte with [254] ([0xfe])
  produces zero if and only if the byte is [0] or [1].

  Takes [byte] ([Z]) which is an unsigned 8-bit value in [0, 256).
*)
Lemma swar_byte_non_bool_iff (byte : Z) :
  0 <= byte < 256 ->
  (Z.land byte 254 = 0 <-> byte <= 1).
Proof.
  intros Hrange.
  split.
  - intros Hzero.
    destruct (Z_le_gt_dec byte 1) as [Hle | Hgt].
    + exact Hle.
    + exfalso.
      assert (Hdiv : 1 <= byte / 2) by (apply Z.div_le_lower_bound; lia).
      assert (Hlt : byte / 2 < 128) by (apply Z.div_lt_upper_bound; lia).
      assert (Hnz : Z.testbit (Z.land byte 254) (Z.log2 (byte / 2) + 1) = true).
      * rewrite Z.land_spec.
        rewrite Bool.andb_true_iff.
        split.
        -- assert (Hpos : 0 < byte / 2) by lia.
           assert (Hlog : 0 <= Z.log2 (byte / 2)) by (apply Z.log2_nonneg).
           rewrite <- (Z.shiftr_spec byte 1 (Z.log2 (byte / 2))) by lia.
           rewrite Z.shiftr_div_pow2 by lia.
           change (2 ^ 1) with 2.
           apply Z.bit_log2.
           lia.
        -- assert (Hlog_range : 0 <= Z.log2 (byte / 2) <= 6).
           { split; [apply Z.log2_nonneg |].
             assert (Hle127 : byte / 2 <= 127) by lia.
             apply Z.log2_le_mono in Hle127.
             change (Z.log2 127) with 6 in Hle127.
             lia. }
           assert (Hidx : 1 <= Z.log2 (byte / 2) + 1 <= 7) by lia.
           set (bit_index := Z.log2 (byte / 2) + 1) in *.
           assert (Hcases :
             bit_index = 1 \/ bit_index = 2 \/ bit_index = 3 \/ bit_index = 4 \/
             bit_index = 5 \/ bit_index = 6 \/ bit_index = 7) by lia.
           destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
             vm_compute;
             reflexivity.
      * rewrite Hzero in Hnz.
        rewrite Z.bits_0 in Hnz.
        discriminate Hnz.
  - intros Hle.
    assert (Hcases : byte = 0 \/ byte = 1) by lia.
    destruct Hcases as [-> | ->];
      vm_compute;
      reflexivity.
Qed.

(**
  [swar_byte_land_bound] proves that masking a byte with [254] stays in the unsigned
  8-bit range.

  Takes [byte] ([Z]) which is an unsigned 8-bit value in [0, 256).
*)
Lemma swar_byte_land_bound (byte : Z) :
  0 <= byte < 256 ->
  0 <= Z.land byte 254 < 256.
Proof.
  intros Hbyte.
  split.
  - apply Z.land_nonneg.
    left.
    lia.
  - destruct (Z.eq_dec (Z.land byte 254) 0) as [-> | Hnz].
    + lia.
    + apply Z.log2_lt_cancel.
      change (Z.log2 256) with 8.
      destruct (Z_lt_ge_dec (Z.log2 (Z.land byte 254)) 8) as [Hlt | Hge].
      * exact Hlt.
      * exfalso.
        assert (Hpos : 0 < Z.land byte 254).
        { pose proof (Z.land_nonneg byte 254) as Hnn.
          lia. }
        pose proof (Z.bit_log2 (Z.land byte 254) Hpos) as Hbit.
        rewrite Z.land_spec in Hbit.
        rewrite Bool.andb_true_iff in Hbit.
        destruct Hbit as [_ Hmask].
        rewrite (Z.bits_above_log2 254 (Z.log2 (Z.land byte 254))) in Hmask.
        -- discriminate Hmask.
        -- lia.
        -- change (Z.log2 254) with 7.
           lia.
Qed.

(**
  [swar_non_bool_mask_zero_iff] proves the soundness and completeness of the 8-byte SWAR
  boolean vector check: masking a little-endian 64-bit word with [0xfefefefefefefefe]
  yields zero if and only if every one of its eight constituent bytes lies in [{0, 1}].

  Takes [b0] ([Z]) which is byte 0 of the 8-byte lane.
  Takes [b1] ([Z]) which is byte 1 of the 8-byte lane.
  Takes [b2] ([Z]) which is byte 2 of the 8-byte lane.
  Takes [b3] ([Z]) which is byte 3 of the 8-byte lane.
  Takes [b4] ([Z]) which is byte 4 of the 8-byte lane.
  Takes [b5] ([Z]) which is byte 5 of the 8-byte lane.
  Takes [b6] ([Z]) which is byte 6 of the 8-byte lane.
  Takes [b7] ([Z]) which is byte 7 of the 8-byte lane.
*)
Lemma swar_non_bool_mask_zero_iff
    (b0 b1 b2 b3 b4 b5 b6 b7 : Z) :
  0 <= b0 < 256 ->
  0 <= b1 < 256 ->
  0 <= b2 < 256 ->
  0 <= b3 < 256 ->
  0 <= b4 < 256 ->
  0 <= b5 < 256 ->
  0 <= b6 < 256 ->
  0 <= b7 < 256 ->
  (Z.land
     (SliceOps.decode_le SliceOps.EW64 [b0; b1; b2; b3; b4; b5; b6; b7])
     18374403900871474942 = 0 <->
   b0 <= 1 /\ b1 <= 1 /\ b2 <= 1 /\ b3 <= 1 /\
   b4 <= 1 /\ b5 <= 1 /\ b6 <= 1 /\ b7 <= 1).
Proof.
  intros Hb0 Hb1 Hb2 Hb3 Hb4 Hb5 Hb6 Hb7.
  assert (Hword :
    SliceOps.decode_le SliceOps.EW64 [b0; b1; b2; b3; b4; b5; b6; b7] =
    b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 *
      (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))).
  { unfold SliceOps.decode_le.
    rewrite !Z.mod_small by lia.
    lia. }
  rewrite Hword.
  assert (Hstep :
    forall (head tail mask : Z),
      0 <= head < 256 ->
      0 <= tail ->
      0 <= mask ->
      Z.land (head + 256 * tail) (254 + 256 * mask) =
      Z.land head 254 + 256 * Z.land tail mask).
  { intros head tail mask Hhead Htail Hmask.
    apply Z.bits_inj'.
    intros bit_index Hbit.
    rewrite Z.land_spec.
    assert (Hsplit :
      forall (lo hi : Z),
        0 <= lo < 256 ->
        0 <= hi ->
        Z.testbit (lo + 256 * hi) bit_index =
        if bit_index <? 8 then Z.testbit lo bit_index
        else Z.testbit hi (bit_index - 8)).
    { intros lo hi Hlo Hhi.
      replace bit_index with (0 + bit_index) at 1 by lia.
      rewrite <- Z.shiftr_spec by lia.
      rewrite Z.bit0_odd.
      rewrite Z.shiftr_div_pow2 by lia.
      destruct (Z.ltb_spec bit_index 8) as [Hlt | Hge].
      - replace bit_index with (0 + bit_index) at 2 by lia.
        rewrite <- Z.shiftr_spec by lia.
        rewrite Z.bit0_odd.
        rewrite Z.shiftr_div_pow2 by lia.
        assert (Hpow : 256 = 2 ^ bit_index * (2 * 2 ^ (7 - bit_index))).
        { rewrite <- Z.pow_succ_r by lia.
          rewrite <- Z.pow_add_r by lia.
          replace (bit_index + Z.succ (7 - bit_index)) with 8 by lia.
          reflexivity. }
        rewrite Hpow.
        replace (lo + 2 ^ bit_index * (2 * 2 ^ (7 - bit_index)) * hi)
          with (lo + (2 * (2 ^ (7 - bit_index) * hi)) * 2 ^ bit_index) by lia.
        rewrite Z.div_add by (pose proof (Z.pow_pos_nonneg 2 bit_index ltac:(lia) Hbit); lia).
        rewrite Z.odd_add_mul_2.
        reflexivity.
      - replace (bit_index - 8) with (0 + (bit_index - 8)) at 1 by lia.
        rewrite <- Z.shiftr_spec by lia.
        rewrite Z.bit0_odd.
        rewrite Z.shiftr_div_pow2 by lia.
        replace bit_index with (8 + (bit_index - 8)) at 1 by lia.
        rewrite Z.pow_add_r by lia.
        rewrite <- Z.div_div
          by (pose proof (Z.pow_pos_nonneg 2 (bit_index - 8) ltac:(lia) ltac:(lia)); lia).
        change (2 ^ 8) with 256.
        replace (lo + 256 * hi) with (lo + hi * 256) by lia.
        rewrite Z.div_add by lia.
        rewrite (Z.div_small lo 256 Hlo).
        rewrite Z.add_0_l.
        reflexivity. }
    pose proof (swar_byte_land_bound head Hhead) as HlandLo.
    rewrite Hsplit by lia.
    rewrite Hsplit by lia.
    rewrite Hsplit.
    - destruct (Z.ltb_spec bit_index 8) as [Hlt | Hge];
        rewrite Z.land_spec;
        reflexivity.
    - exact HlandLo.
    - apply Z.land_nonneg.
      left.
      exact Htail. }
  replace 18374403900871474942
    with (254 + 256 * (254 + 256 * (254 + 256 * (254 + 256 *
      (254 + 256 * (254 + 256 * (254 + 256 * 254))))))) by reflexivity.
  rewrite Hstep by lia.
  rewrite Hstep by lia.
  rewrite Hstep by lia.
  rewrite Hstep by lia.
  rewrite Hstep by lia.
  rewrite Hstep by lia.
  rewrite Hstep by lia.
  pose proof (swar_byte_land_bound b0 Hb0) as Hl0.
  pose proof (swar_byte_land_bound b1 Hb1) as Hl1.
  pose proof (swar_byte_land_bound b2 Hb2) as Hl2.
  pose proof (swar_byte_land_bound b3 Hb3) as Hl3.
  pose proof (swar_byte_land_bound b4 Hb4) as Hl4.
  pose proof (swar_byte_land_bound b5 Hb5) as Hl5.
  pose proof (swar_byte_land_bound b6 Hb6) as Hl6.
  pose proof (swar_byte_land_bound b7 Hb7) as Hl7.
  pose proof (swar_byte_non_bool_iff b0 Hb0) as Heq0.
  pose proof (swar_byte_non_bool_iff b1 Hb1) as Heq1.
  pose proof (swar_byte_non_bool_iff b2 Hb2) as Heq2.
  pose proof (swar_byte_non_bool_iff b3 Hb3) as Heq3.
  pose proof (swar_byte_non_bool_iff b4 Hb4) as Heq4.
  pose proof (swar_byte_non_bool_iff b5 Hb5) as Heq5.
  pose proof (swar_byte_non_bool_iff b6 Hb6) as Heq6.
  pose proof (swar_byte_non_bool_iff b7 Hb7) as Heq7.
  split.
  - intros Hzero.
    repeat split;
      lia.
  - intros (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    lia.
Qed.

(**
  [wp_hseq_step] splits a sequenced statement in [GoEffectsExt.wp] without unfolding the
  rest of the statement tree.

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [first_stmt] ([E.hstmt]) which executes first.
  Takes [second_stmt] ([E.hstmt]) which executes second.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
*)
Lemma wp_hseq_step program specs panic_prop strict level invs
    first_stmt second_stmt post ret_post env heap :
  GoEffectsExt.wp program specs panic_prop strict level invs first_stmt
    (GoEffects.Posts
       (GoEffectsExt.wp program specs panic_prop strict level invs
          second_stmt post ret_post)
       (GoEffects.on_break post)
       (GoEffects.on_continue post))
    ret_post env heap ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HSeq first_stmt second_stmt) post ret_post env heap.
Proof.
  exact (fun H => H).
Qed.

(**
  [wp_hskip_single] steps a single [E.HSkip] statement directly to the normal
  continuation postcondition.

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
*)
Lemma wp_hskip_single program specs panic_prop strict level invs
    post ret_post env heap :
  GoEffects.on_normal post env heap ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    E.HSkip post ret_post env heap.
Proof.
  exact (fun H => H).
Qed.

(**
  [wp_hassign_single] steps a single [E.HAssign] statement at extension level [4] or
  higher using [StringOps4.assign_local].

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which is the destination register name.
  Takes [rhs] ([E.hexpr]) which is the right-hand expression.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [val] ([Memory.mem_value]) which is the evaluated value.
  Takes [next_env] ([E.env]) which is the updated register environment.
*)
Lemma wp_hassign_single program specs panic_prop strict level invs
    target rhs post ret_post env heap val next_env :
  Nat.leb 4 level = true ->
  H.eval_expr (E.lower_expr program env rhs) env = Some val ->
  StringOps4.assign_local target val env = Some next_env ->
  GoEffects.on_normal post next_env heap ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HAssign target rhs) post ret_post env heap.
Proof.
  intros Hlevel Heval Hassign Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec.
  rewrite Hlevel.
  cbn [StringOps4.heap_execute].
  rewrite Heval.
  unfold StringOps4.write_register.
  rewrite Hassign.
  exact Hpost.
Qed.

(**
  [wp_hassign0_single] steps a single [E.HAssign] statement at extension level below [4]
  using [H.assign_local].

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which is the destination register name.
  Takes [rhs] ([E.hexpr]) which is the right-hand expression.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [val] ([Memory.mem_value]) which is the evaluated value.
  Takes [next_env] ([E.env]) which is the updated register environment.
*)
Lemma wp_hassign0_single program specs panic_prop strict level invs
    target rhs post ret_post env heap val next_env :
  Nat.leb 4 level = false ->
  H.eval_expr (E.lower_expr program env rhs) env = Some val ->
  H.assign_local target val env = Some next_env ->
  GoEffects.on_normal post next_env heap ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HAssign target rhs) post ret_post env heap.
Proof.
  intros Hlevel Heval Hassign Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec.
  rewrite Hlevel.
  cbn [H.execute].
  rewrite Heval.
  unfold H.write_register.
  rewrite Hassign.
  exact Hpost.
Qed.

(**
  [wp_hnumeric_single] steps a single [E.HNumeric] statement directly.

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which is the destination register name.
  Takes [op] ([Numeric.op]) which is the numeric operator.
  Takes [args] ([list E.hexpr]) which are the operand expressions.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [vals] ([list Memory.mem_value]) which are the evaluated operands.
  Takes [val] ([Memory.mem_value]) which is the numeric result.
  Takes [next_env] ([E.env]) which is the updated register environment.
*)
Lemma wp_hnumeric_single program specs panic_prop strict level invs
    target op args post ret_post env heap vals val next_env :
  E.eval_values program args env = Some vals ->
  Numeric.eval op vals = Numeric.Result val ->
  H.assign_local target val env = Some next_env ->
  GoEffects.on_normal post next_env heap ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HNumeric target op args) post ret_post env heap.
Proof.
  intros Heval Hnum Hassign Hpost.
  cbn [GoEffectsExt.wp].
  rewrite Heval, Hnum, Hassign.
  exact Hpost.
Qed.

(**
  [wp_hif_single] steps a single [E.HIf] statement directly.

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [cond_expr] ([E.hexpr]) which is the branch condition expression.
  Takes [then_stmt] ([E.hstmt]) which is the true branch.
  Takes [else_stmt] ([E.hstmt]) which is the false branch.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [cond_val] ([bool]) which is the evaluated condition boolean.
*)
Lemma wp_hif_single program specs panic_prop strict level invs
    cond_expr then_stmt else_stmt post ret_post env heap cond_val :
  E.eval_expr program cond_expr env = Some (Memory.Leaf (Core.VBool cond_val)) ->
  (if cond_val
   then GoEffectsExt.wp program specs panic_prop strict level invs
          then_stmt post ret_post env heap
   else GoEffectsExt.wp program specs panic_prop strict level invs
          else_stmt post ret_post env heap) ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HIf cond_expr then_stmt else_stmt) post ret_post env heap.
Proof.
  intros Hcond Hbranch.
  cbn [GoEffectsExt.wp].
  rewrite Hcond.
  exact Hbranch.
Qed.

(**
  [wp_hreturn_single] steps a single [E.HReturn] statement directly.

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [results] ([list E.hexpr]) which are the return expressions.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [vals] ([list Memory.mem_value]) which are the evaluated results.
*)
Lemma wp_hreturn_single program specs panic_prop strict level invs
    results post ret_post env heap vals :
  E.eval_values program results env = Some vals ->
  ret_post vals heap ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HReturn results) post ret_post env heap.
Proof.
  intros Heval Hret.
  cbn [GoEffectsExt.wp].
  rewrite Heval.
  exact Hret.
Qed.

(**
  [wp_hcall_slice_single] steps a single slice-intrinsic [E.HCall] at extension level
  [5].

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [dst] ([list string]) which are the destination register names.
  Takes [callee] ([string]) which is the intrinsic identifier.
  Takes [args] ([list E.hexpr]) which are the call argument expressions.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [op] ([SliceOps.op]) which is the resolved slice intrinsic.
  Takes [vals] ([list Memory.mem_value]) which are the evaluated arguments.
*)
Lemma wp_hcall_slice_single program specs panic_prop strict invs
    dst callee args post ret_post env heap op vals :
  SliceOps.slice_call program callee = Some op ->
  E.eval_values program args env = Some vals ->
  (forall growth,
     match SliceOps.eval growth op vals heap with
     | SliceOps.Values results next_heap =>
         match StringOps4.assign_results dst results env with
         | Some next_env => GoEffects.on_normal post next_env next_heap
         | None => False
         end
     | SliceOps.Panic _ => panic_prop
     | SliceOps.Ill => False
     end) ->
  GoEffectsExt.wp program specs panic_prop strict 5 invs
    (E.HCall dst callee args) post ret_post env heap.
Proof.
  intros Hop Hvals Hbody.
  cbn [GoEffectsExt.wp].
  rewrite Hop, Hvals.
  unfold GoEffectsExt.swp5.
  intro growth.
  specialize (Hbody growth).
  destruct (SliceOps.eval growth op vals heap) as [results next_heap | payload |];
    [| exact Hbody | contradiction].
  unfold GoEffectsExt.w_results.
  cbn [Nat.leb].
  destruct (StringOps4.assign_results dst results env);
    [exact Hbody | contradiction].
Qed.

(**
  [wp_hcall_str3_single] steps a single [StringOps3] intrinsic call.

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [dst] ([list string]) which are the destination register names.
  Takes [callee] ([string]) which is the intrinsic identifier.
  Takes [args] ([list E.hexpr]) which are the call argument expressions.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [op] ([StringOps3.op]) which is the resolved string intrinsic.
  Takes [vals] ([list Memory.mem_value]) which are the evaluated arguments.
*)
Lemma wp_hcall_str3_single program specs panic_prop strict level invs
    dst callee args post ret_post env heap op vals :
  SliceOps.slice_call program callee = None ->
  StringOps3.string_call program callee = Some op ->
  Nat.leb 3 level = true ->
  E.eval_values program args env = Some vals ->
  (match StringOps3.eval op vals with
   | StringOps3.Values results =>
       match GoEffectsExt.w_results level dst results env with
       | Some next_env => GoEffects.on_normal post next_env heap
       | None => False
       end
   | StringOps3.Panic _ => panic_prop
   | StringOps3.Ill => False
   end) ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HCall dst callee args) post ret_post env heap.
Proof.
  intros Hslice Hstr3 Hlevel Hvals Hbody.
  cbn [GoEffectsExt.wp].
  rewrite Hslice, Hstr3, Hlevel, Hvals.
  unfold GoEffectsExt.swp3.
  destruct (StringOps3.eval op vals) as [results | payload |];
    [| exact Hbody | contradiction].
  destruct (GoEffectsExt.w_results level dst results env);
    [exact Hbody | contradiction].
Qed.

(**
  [wp_hcall_user_single] steps a user-defined function call using its contract from
  [specs] at any extension level.

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [dst] ([list string]) which are the destination register names.
  Takes [callee] ([string]) which is the callee function identifier.
  Takes [args] ([list E.hexpr]) which are the call argument expressions.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [vals] ([list Memory.mem_value]) which are the evaluated arguments.
  Takes [fn] ([E.hfunction]) which is the resolved callee function.
  Takes [callee_env] ([E.env]) which is the callee's initial environment.
*)
Lemma wp_hcall_user_single program specs panic_prop level invs
    dst callee args post ret_post env heap vals fn callee_env :
  SliceOps.slice_call program callee = None ->
  StringOps3.string_call program callee = None ->
  StringOps2.string_call program callee = None ->
  StringOps.string_call program callee = None ->
  E.eval_values program args env = Some vals ->
  E.prepare_function program callee [] vals = inl (fn, callee_env) ->
  GoEffects.arity true dst (E.function_results fn)
    (GoEffects.spec_pre (specs callee) callee_env heap /\
     forall results next_heap,
       GoEffects.spec_post (specs callee) callee_env heap results next_heap ->
       GoEffects.ret_hyp true (E.function_results fn) results
         match GoEffectsExt.w_results level dst results env with
         | Some next_env => GoEffects.on_normal post next_env next_heap
         | None => False
         end) ->
  GoEffectsExt.wp program specs panic_prop true level invs
    (E.HCall dst callee args) post ret_post env heap.
Proof.
  intros Hs5 Hs3 Hs2 Hs1 Hvals Hprep Hbody.
  cbn [GoEffectsExt.wp].
  rewrite Hs5, Hs3, Hs2, Hs1, Hvals, Hprep.
  exact Hbody.
Qed.

(**
  [wp_hallocate_single] steps a single [E.HAllocate] statement directly.

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which is the destination pointer register name.
  Takes [type_id] ([string]) which is the allocated Go struct type identifier.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [desc] ([Memory.type_desc]) which is the resolved type descriptor.
  Takes [next_env] ([E.env]) which is the updated register environment.
*)
Lemma wp_hallocate_single program specs panic_prop strict level invs
    target type_id post ret_post env heap desc next_env :
  H.lookup type_id (E.types program) = Some desc ->
  H.assign_local target
    (Memory.PointerValue type_id (Memory.Addr (S (List.length heap)) [])) env =
    Some next_env ->
  GoEffects.on_normal post next_env
    (heap ++ [Memory.Object desc (Memory.zero desc)])%list ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HAllocate target type_id) post ret_post env heap.
Proof.
  intros Hlookup Hassign Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffects.prim, H.execute, E.heap_program.
  cbn [H.types].
  rewrite Hlookup.
  unfold Memory.allocate, H.write_register.
  rewrite Hassign.
  exact Hpost.
Qed.

(**
  [wp_hstore_single] steps a single [E.HStore] statement directly.

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [place] ([E.hplace]) which is the destination memory place.
  Takes [rhs] ([E.hexpr]) which is the stored value expression.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [val] ([Memory.mem_value]) which is the evaluated stored value.
  Takes [addr] ([Memory.address]) which is the resolved memory address.
  Takes [next_heap] ([Memory.heap]) which is the updated memory heap.
*)
Lemma wp_hstore_single program specs panic_prop strict level invs
    place rhs post ret_post env heap val addr next_heap :
  H.eval_expr (E.lower_expr program env rhs) env = Some val ->
  H.resolve_place (E.heap_program program) heap env
    (E.lower_place program env place) = H.Address addr ->
  Memory.store heap addr val = Memory.Ok next_heap ->
  GoEffects.on_normal post env next_heap ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HStore place rhs) post ret_post env heap.
Proof.
  intros Heval Hplace Hstore Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffects.prim, H.execute, H.with_place.
  rewrite Heval, Hplace, Hstore.
  exact Hpost.
Qed.

(**
  [wp_hload_single] steps a single [E.HLoad] statement at extension level [4] or higher
  using [StringOps4.assign_local].

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which is the destination register name.
  Takes [place] ([E.hplace]) which is the source memory place.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [addr] ([Memory.address]) which is the resolved memory address.
  Takes [val] ([Memory.mem_value]) which is the loaded value.
  Takes [next_env] ([E.env]) which is the updated register environment.
*)
Lemma wp_hload_single program specs panic_prop strict level invs
    target place post ret_post env heap addr val next_env :
  Nat.leb 4 level = true ->
  H.resolve_place (E.heap_program program) heap env
    (E.lower_place program env place) = H.Address addr ->
  Memory.load heap addr = Memory.Ok val ->
  StringOps4.assign_local target val env = Some next_env ->
  GoEffects.on_normal post next_env heap ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HLoad target place) post ret_post env heap.
Proof.
  intros Hlevel Hplace Hload Hassign Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec.
  rewrite Hlevel.
  cbn [StringOps4.heap_execute].
  unfold H.with_place.
  rewrite Hplace, Hload.
  unfold StringOps4.write_register.
  rewrite Hassign.
  exact Hpost.
Qed.

(**
  [wp_hload0_single] steps a single [E.HLoad] statement at extension level below [4]
  using [H.assign_local].

  Takes [program] ([E.program]) which is the exported Go program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee contracts.
  Takes [panic_prop] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which selects strictness of stuck states.
  Takes [level] ([nat]) which selects the language extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [target] ([string]) which is the destination register name.
  Takes [place] ([E.hplace]) which is the source memory place.
  Takes [post] ([GoEffects.posts]) which is the continuation postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current register environment.
  Takes [heap] ([Memory.heap]) which is the current memory heap.
  Takes [addr] ([Memory.address]) which is the resolved memory address.
  Takes [val] ([Memory.mem_value]) which is the loaded value.
  Takes [next_env] ([E.env]) which is the updated register environment.
*)
Lemma wp_hload0_single program specs panic_prop strict level invs
    target place post ret_post env heap addr val next_env :
  Nat.leb 4 level = false ->
  H.resolve_place (E.heap_program program) heap env
    (E.lower_place program env place) = H.Address addr ->
  Memory.load heap addr = Memory.Ok val ->
  H.assign_local target val env = Some next_env ->
  GoEffects.on_normal post next_env heap ->
  GoEffectsExt.wp program specs panic_prop strict level invs
    (E.HLoad target place) post ret_post env heap.
Proof.
  intros Hlevel Hplace Hload Hassign Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec.
  rewrite Hlevel.
  cbn [H.execute].
  unfold H.with_place.
  rewrite Hplace, Hload.
  unfold H.write_register.
  rewrite Hassign.
  exact Hpost.
Qed.

(**
  [same_shape_interface] proves that any two interface-typed values share the same
  register shape for [StringOps4.assign_local].

  Takes [left_val] ([Memory.mem_value]) which is the existing register value.
  Takes [right_val] ([Memory.mem_value]) which is the new register value.
*)
Lemma same_shape_interface (left_val right_val : Memory.mem_value) :
  Memory.typed Memory.Interface left_val = true ->
  Memory.typed Memory.Interface right_val = true ->
  StringOps4.H.same_shape left_val right_val = true.
Proof.
  intros Hleft Hright.
  destruct (EntryHeap.typed_interface_inv _ Hleft) as [x1 [-> Hvalid1]].
  destruct (EntryHeap.typed_interface_inv _ Hright) as [x2 [-> Hvalid2]].
  cbn in Hvalid1, Hvalid2 |- *.
  rewrite Hvalid1, Hvalid2.
  reflexivity.
Qed.

(**
  [same_shape_word] proves that any two word values of the same width share the same
  register shape for [StringOps4.assign_local].

  Takes [kind] ([Words.kind]) which is the word width.
  Takes [left_val] ([Memory.mem_value]) which is the existing register value.
  Takes [right_val] ([Memory.mem_value]) which is the new register value.
*)
Lemma same_shape_word
    (kind : Words.kind)
    (left_val right_val : Memory.mem_value) :
  Memory.typed (Memory.Word kind) left_val = true ->
  Memory.typed (Memory.Word kind) right_val = true ->
  StringOps4.H.same_shape left_val right_val = true.
Proof.
  intros Hleft Hright.
  destruct (EntryHeap.typed_word_inv _ _ Hleft) as [z1 [-> Hvalid1]].
  destruct (EntryHeap.typed_word_inv _ _ Hright) as [z2 [-> Hvalid2]].
  unfold StringOps4.H.same_shape, Words.value_validb.
  cbn.
  rewrite (proj2 (Words.kind_eqb_true_iff kind kind) eq_refl).
  rewrite Hvalid1, Hvalid2.
  reflexivity.
Qed.

(**
  [assign_results_one] reduces a single-result [StringOps4.assign_results] call to a
  single [StringOps4.assign_local] call.

  Takes [name] ([string]) which is the destination register name.
  Takes [val] ([Memory.mem_value]) which is the assigned value.
  Takes [env] ([E.env]) which is the initial environment.
  Takes [next_env] ([E.env]) which is the updated environment.
*)
Lemma assign_results_one
    (name : string)
    (val : Memory.mem_value)
    (env next_env : E.env) :
  StringOps4.assign_local name val env = Some next_env ->
  StringOps4.assign_results [name] [val] env = Some next_env.
Proof.
  intros Hassign.
  cbn [StringOps4.assign_results].
  rewrite Hassign.
  reflexivity.
Qed.

(**
  [assign_results_two] reduces a two-result [StringOps4.assign_results] call to two
  sequential [StringOps4.assign_local] calls.

  Takes [first_name] ([string]) which is the first destination register name.
  Takes [second_name] ([string]) which is the second destination register name.
  Takes [first_val] ([Memory.mem_value]) which is the first assigned value.
  Takes [second_val] ([Memory.mem_value]) which is the second assigned value.
  Takes [env] ([E.env]) which is the initial environment.
  Takes [mid_env] ([E.env]) which is the intermediate environment.
  Takes [next_env] ([E.env]) which is the final environment.
*)
Lemma assign_results_two
    (first_name second_name : string)
    (first_val second_val : Memory.mem_value)
    (env mid_env next_env : E.env) :
  StringOps4.assign_local first_name first_val env = Some mid_env ->
  StringOps4.assign_local second_name second_val mid_env = Some next_env ->
  StringOps4.assign_results [first_name; second_name] [first_val; second_val] env =
    Some next_env.
Proof.
  intros Hfirst Hsecond.
  cbn [StringOps4.assign_results].
  rewrite Hfirst, Hsecond.
  reflexivity.
Qed.

(**
  [valid_of_typed_interface] extracts [Memory.value_valid] from an interface typing
  witness.

  Takes [val] ([Memory.mem_value]) which is the interface-typed value.
*)
Lemma valid_of_typed_interface (val : Memory.mem_value) :
  Memory.typed Memory.Interface val = true ->
  Memory.value_valid val = true.
Proof.
  intros Htyped.
  destruct (EntryHeap.typed_interface_inv _ Htyped) as [inner [-> Hvalid]].
  exact Hvalid.
Qed.

(**
  [and8_bounds] proves that [StringOps3.and8] always produces an unsigned 8-bit integer
  in [0, 256).

  Takes [left_val] ([Z]) which is the left operand.
  Takes [right_val] ([Z]) which is the right operand.
*)
Lemma and8_bounds (left_val right_val : Z) :
  0 <= StringOps3.and8 left_val right_val < 256.
Proof.
  unfold StringOps3.and8, StringOps2.wrap8.
  destruct ((0 <=? Z.land left_val right_val) &&
            (Z.land left_val right_val <? 256)) eqn:Hbounds.
  - rh_bool_to_prop.
    lia.
  - apply Z.mod_pos_bound.
    lia.
Qed.

(**
  [vslice_reg_inv] unpacks a [GoSlices.vslice_reg] predicate into either a valid backing
  slice header or a nil interface slice.

  Takes [heap] ([Memory.heap]) which is the memory heap.
  Takes [args] ([E.env]) which is the argument environment.
  Takes [name] ([string]) which is the slice parameter name.
  Takes [val] ([Memory.mem_value]) which is the parameter value.
*)
Lemma vslice_reg_inv
    (heap : Memory.heap)
    (args : E.env)
    (name : string)
    (val : Memory.mem_value) :
  H.lookup name args = Some val ->
  GoSlices.vslice_reg heap args name ->
  (exists backing offset length capacity,
     SliceOps.hdr_opt val = Some (backing, offset, length, capacity) /\
     (offset + capacity <= List.length (SliceOps.vcontents heap (Some backing)))%nat /\
     (length <= capacity)%nat /\
     Z.of_nat capacity < Core.int64_half) \/
  (SliceOps.hdr_opt val = None /\ val = Memory.InterfaceValue None).
Proof.
  intros Hlookup Hreg.
  unfold GoSlices.vslice_reg in Hreg.
  rewrite Hlookup in Hreg.
  unfold SliceOps.vok in Hreg.
  destruct (SliceOps.hdr_opt val) as [[[[backing offset] length] capacity] |] eqn:Hhdr.
  - left.
    destruct (SliceOps.hdr_opt_view val backing offset length capacity Hhdr)
      as (_ & _ & Hle & Hlt).
    exists backing, offset, length, capacity.
    repeat split;
      assumption.
  - right.
    split;
      [reflexivity | exact Hreg].
Qed.

(**
  [vseq_length_hdr] computes the length of [GoSlices.vseq_of] for a non-nil slice
  header.

  Takes [val] ([Memory.mem_value]) which is the slice header value.
  Takes [backing] ([nat]) which is the backing block identifier.
  Takes [offset] ([nat]) which is the slice start offset.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
*)
Lemma vseq_length_hdr
    (val : Memory.mem_value)
    (backing offset length capacity : nat) :
  SliceOps.hdr_opt val = Some (backing, offset, length, capacity) ->
  RSE.length (GoSlices.vseq_of (Some val)) = Z.of_nat length.
Proof.
  intros Hhdr.
  unfold GoSlices.vseq_of, RSE.length.
  cbn [RSE.elems].
  rewrite repeat_length.
  unfold SliceOps.vlen.
  rewrite Hhdr.
  reflexivity.
Qed.

(**
  [vfield_index_hdr] computes the [index]-th field entry of a struct slice from its
  backing heap contents.

  Takes [heap] ([Memory.heap]) which is the memory heap.
  Takes [val] ([Memory.mem_value]) which is the struct slice header value.
  Takes [backing] ([nat]) which is the backing block identifier.
  Takes [offset] ([nat]) which is the slice start offset.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
  Takes [field] ([string]) which is the struct field name.
  Takes [zero_field] ([Memory.mem_value]) which is the field's zero value.
  Takes [index] ([Z]) which is the element index within the slice.
*)
Lemma vfield_index_hdr
    (heap : Memory.heap)
    (val : Memory.mem_value)
    (backing offset length capacity : nat)
    (field : string)
    (zero_field : Memory.mem_value)
    (index : Z) :
  SliceOps.hdr_opt val = Some (backing, offset, length, capacity) ->
  0 <= index < Z.of_nat length ->
  RSE.index (GoSlices.vfield_of heap (Some val) field zero_field) index =
  SliceOps.num_of
    (SliceOps.conform zero_field
       (SliceOps.field_or zero_field field
          (nth (offset + Z.to_nat index)
             (SliceOps.vcontents heap (Some backing))
             (Memory.RecordValue [])))).
Proof.
  intros Hhdr Hindex.
  unfold GoSlices.vfield_of, RSE.index, RSE.length.
  cbn [RSE.elems].
  rewrite SliceOps.length_vfield_elems.
  assert (Hvlen : SliceOps.vlen val = length).
  { unfold SliceOps.vlen.
    rewrite Hhdr.
    reflexivity. }
  rewrite Hvlen.
  destruct (Z.leb_spec 0 index); [| lia].
  destruct (Z.ltb_spec index (Z.of_nat length)); [| lia].
  cbn [andb].
  rewrite SliceOps.nth_vfield_elems by (rewrite Hvlen; lia).
  rewrite (SliceOps.nth_velems_hdr heap val backing offset length capacity
             (Z.to_nat index) Hhdr) by lia.
  reflexivity.
Qed.

(**
  [cword_u32_bounds] proves kind, validity, and unsigned 32-bit range for a coerced
  [Uint32] word from [SliceOps.cword].

  Takes [word] ([Memory.mem_value]) which is the value coerced to [Uint32].
*)
Lemma cword_u32_bounds (word : Memory.mem_value) :
  let coerced := SliceOps.cword (Words.Word Words.Uint32 0) word in
  Words.value_kind coerced = Words.Uint32 /\
  Words.value_validb coerced = true /\
  0 <= Words.value_integer coerced < 4294967296.
Proof.
  cbn.
  assert (Hkind :
    Words.value_kind (SliceOps.cword (Words.Word Words.Uint32 0) word) = Words.Uint32).
  { exact (SliceOps.cword_kind (Words.Word Words.Uint32 0) word). }
  assert (Hvalid :
    Words.value_validb (SliceOps.cword (Words.Word Words.Uint32 0) word) = true).
  { apply SliceOps.cword_valid.
    reflexivity. }
  repeat split;
    [exact Hkind | exact Hvalid | |];
    pose proof (proj1 (Words.value_validb_true_iff _) Hvalid) as Hrange;
    unfold Words.in_range, Words.lower_bound, Words.upper_bound in Hrange;
    rewrite Hkind in Hrange;
    cbn in Hrange;
    unfold Words.uint32_modulus in Hrange;
    lia.
Qed.

(**
  [segment_cons_hd] splits a non-empty [SliceOps.segment] into its head element and tail
  list.

  Takes [offset] ([nat]) which is the segment start index.
  Takes [count] ([nat]) which is the positive segment length.
  Takes [elems] ([list Z]) which is the backing element list.
*)
Lemma segment_cons_hd (offset count : nat) (elems : list Z) :
  (1 <= count)%nat ->
  (offset + count <= List.length elems)%nat ->
  exists tail, SliceOps.segment offset count elems = nth offset elems 0 :: tail.
Proof.
  intros Hcount Hlen.
  unfold SliceOps.segment.
  destruct count as [| rest]; [lia |].
  destruct (skipn offset elems) as [| head tail] eqn:Hskip.
  - pose proof (length_skipn offset elems) as HskipLen.
    rewrite Hskip in HskipLen.
    cbn in HskipLen.
    lia.
  - exists (firstn rest tail).
    cbn [firstn].
    f_equal.
    replace offset with (offset + 0)%nat by lia.
    rewrite <- nth_skipn, Hskip.
    reflexivity.
Qed.

(**
  [hseq_length_hdr] computes the length of [GoSlices.hseq_of] for a non-nil byte or
  integer slice header.

  Takes [heap] ([Memory.heap]) which is the memory heap.
  Takes [val] ([Memory.mem_value]) which is the slice header value.
  Takes [backing] ([nat]) which is the backing block identifier.
  Takes [offset] ([nat]) which is the slice start offset.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
*)
Lemma hseq_length_hdr
    (heap : Memory.heap)
    (val : Memory.mem_value)
    (backing offset length capacity : nat) :
  SliceOps.hdr_opt val = Some (backing, offset, length, capacity) ->
  (offset + capacity <= List.length (SliceOps.contents heap (Some backing)))%nat ->
  (length <= capacity)%nat ->
  RSE.length (GoSlices.hseq_of heap (Some val)) = Z.of_nat length.
Proof.
  intros Hhdr Hcap Hle.
  destruct val;
    try discriminate Hhdr.
  unfold GoSlices.hseq_of, RSE.length, SliceOps.hview.
  cbn [RSE.elems].
  rewrite Hhdr.
  rewrite SliceOps.window_segment by lia.
  rewrite SliceOps.length_segment by lia.
  reflexivity.
Qed.

(**
  [hseq_length_nil] computes the length of [GoSlices.hseq_of] for a nil slice value.

  Takes [heap] ([Memory.heap]) which is the memory heap.
*)
Lemma hseq_length_nil (heap : Memory.heap) :
  RSE.length (GoSlices.hseq_of heap (Some (Memory.InterfaceValue None))) = 0.
Proof.
  reflexivity.
Qed.

(**
  [hseq_index_hdr] computes the [index]-th element of [GoSlices.hseq_of] for a non-nil
  slice header.

  Takes [heap] ([Memory.heap]) which is the memory heap.
  Takes [val] ([Memory.mem_value]) which is the slice header value.
  Takes [backing] ([nat]) which is the backing block identifier.
  Takes [offset] ([nat]) which is the slice start offset.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
  Takes [index] ([Z]) which is the element index within the slice.
*)
Lemma hseq_index_hdr
    (heap : Memory.heap)
    (val : Memory.mem_value)
    (backing offset length capacity : nat)
    (index : Z) :
  SliceOps.hdr_opt val = Some (backing, offset, length, capacity) ->
  (offset + capacity <= List.length (SliceOps.contents heap (Some backing)))%nat ->
  (length <= capacity)%nat ->
  0 <= index < Z.of_nat length ->
  RSE.index (GoSlices.hseq_of heap (Some val)) index =
  nth (offset + Z.to_nat index) (SliceOps.contents heap (Some backing)) 0.
Proof.
  intros Hhdr Hcap Hle Hindex.
  destruct val;
    try discriminate Hhdr.
  unfold GoSlices.hseq_of, RSE.index, RSE.length, SliceOps.hview.
  cbn [RSE.elems].
  rewrite Hhdr.
  rewrite SliceOps.window_segment by lia.
  rewrite SliceOps.length_segment by lia.
  destruct (Z.leb_spec 0 index); [| lia].
  destruct (Z.ltb_spec index (Z.of_nat length)); [| lia].
  cbn [andb].
  rewrite SliceOps.nth_segment by lia.
  reflexivity.
Qed.

(**
  [length_app_singleton] simplifies the length of a heap after one allocation.

  Takes [heap] ([list A]) which is the existing heap list.
  Takes [elem] ([A]) which is the newly allocated object.
*)
Lemma length_app_singleton {A : Type} (heap : list A) (elem : A) :
  List.length (heap ++ [elem])%list = S (List.length heap).
Proof.
  rewrite length_app.
  cbn.
  lia.
Qed.

(**
  [nth_error_app2_first] reads the first of two newly allocated objects at index
  [List.length heap].

  Takes [heap] ([list A]) which is the initial heap list.
  Takes [first_obj] ([A]) which is the first allocated object.
  Takes [second_obj] ([A]) which is the second allocated object.
*)
Lemma nth_error_app2_first {A : Type} (heap : list A) (first_obj second_obj : A) :
  nth_error ((heap ++ [first_obj]) ++ [second_obj])%list (List.length heap) =
  Some first_obj.
Proof.
  rewrite nth_error_app1 by (rewrite length_app; cbn; lia).
  apply nth_error_app_last.
Qed.

(**
  [nth_error_app2_second] reads the second of two newly allocated objects at index [S
  (List.length heap)].

  Takes [heap] ([list A]) which is the initial heap list.
  Takes [first_obj] ([A]) which is the first allocated object.
  Takes [second_obj] ([A]) which is the second allocated object.
*)
Lemma nth_error_app2_second {A : Type} (heap : list A) (first_obj second_obj : A) :
  nth_error ((heap ++ [first_obj]) ++ [second_obj])%list (S (List.length heap)) =
  Some second_obj.
Proof.
  rewrite <- (length_app_singleton heap first_obj).
  apply nth_error_app_last.
Qed.

(**
  [put_nth_app2_second] updates the second of two newly allocated objects at index [S
  (List.length heap)].

  Takes [heap] ([list A]) which is the initial heap list.
  Takes [first_obj] ([A]) which is the first allocated object.
  Takes [second_obj] ([A]) which is the previous second object.
  Takes [updated_obj] ([A]) which is the replacement second object.
*)
Lemma put_nth_app2_second
    {A : Type}
    (heap : list A)
    (first_obj second_obj updated_obj : A) :
  Memory.put_nth (S (List.length heap)) updated_obj
    ((heap ++ [first_obj]) ++ [second_obj])%list =
  Some ((heap ++ [first_obj]) ++ [updated_obj])%list.
Proof.
  rewrite <- (length_app_singleton heap first_obj).
  apply put_nth_app_last.
Qed.

(**
  [shiftr_u32_bounds] shows that right-shifting any unsigned 32-bit value by a
  non-negative shift keeps the result in [[0, 2^32)).

  Takes [word] ([Z]) which is the unsigned 32-bit value.
  Takes [shift] ([Z]) which is the non-negative shift count.
*)
Lemma shiftr_u32_bounds (word shift : Z) :
  0 <= word < 4294967296 ->
  0 <= shift ->
  0 <= Z.shiftr word shift < 4294967296.
Proof.
  intros Hword Hshift.
  rewrite Z.shiftr_div_pow2 by lia.
  assert (Hpow : 1 <= 2 ^ shift).
  { change 1 with (2 ^ 0).
    apply Z.pow_le_mono_r; lia. }
  split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; nia.
Qed.

(**
  [land_bound63] bounds the low 6 bits of any non-negative integer to [[0, 64)).

  Takes [value] ([Z]) which is the non-negative integer being masked.
*)
Lemma land_bound63 (value : Z) :
  0 <= value ->
  0 <= Z.land value 63 < 64.
Proof.
  intros Hnonneg.
  replace 63 with (Z.ones 6) by reflexivity.
  rewrite Z.land_ones by lia.
  change (2 ^ 6) with 64.
  apply Z.mod_pos_bound.
  lia.
Qed.

(**
  [shiftl1_u64_bounds] shows that [1 << shift] fits in [uint64] for every shift in [[0,
  64)).

  Takes [shift] ([Z]) which is the bit index in [[0, 64)).
*)
Lemma shiftl1_u64_bounds (shift : Z) :
  0 <= shift < 64 ->
  0 <= Z.shiftl 1 shift < 18446744073709551616.
Proof.
  intros Hshift.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mul_1_l.
  split.
  - apply Z.pow_nonneg.
    lia.
  - change 18446744073709551616 with (2 ^ 64).
    apply Z.pow_lt_mono_r; lia.
Qed.

(**
  [length_frozen] computes the [RSE.length] of a frozen byte slice directly from its
  element list length.

  Takes [elements] ([list Z]) which are the visible slice elements.
  Takes [tail] ([list Z]) which are the spare capacity elements.
*)
Lemma length_frozen (elements tail : list Z) :
  RSE.length (GoSlices.seq_of (Some (SliceOps.frozen elements tail))) =
  Z.of_nat (List.length elements).
Proof.
  unfold GoSlices.seq_of, RSE.length, SliceOps.frozen.
  cbn [RSE.elems].
  rewrite SliceOps.view_inline_norm by reflexivity.
  rewrite length_map.
  reflexivity.
Qed.

(**
  [capacity_frozen] computes the [RSE.capacity] of a frozen byte slice directly from its
  element and tail lengths.

  Takes [elements] ([list Z]) which are the visible slice elements.
  Takes [tail] ([list Z]) which are the spare capacity elements.
*)
Lemma capacity_frozen (elements tail : list Z) :
  RSE.capacity (GoSlices.seq_of (Some (SliceOps.frozen elements tail))) =
  Z.of_nat (List.length elements + List.length tail).
Proof.
  unfold GoSlices.seq_of, RSE.capacity, SliceOps.frozen.
  cbn [RSE.cap RSE.elems].
  rewrite SliceOps.vcap_inline_norm by reflexivity.
  rewrite SliceOps.view_inline_norm by reflexivity.
  rewrite length_map.
  lia.
Qed.

(**
  [length_nil_seq] computes the [RSE.length] of a nil frozen byte slice.
*)
Lemma length_nil_seq :
  RSE.length (GoSlices.seq_of (Some (Memory.InterfaceValue None))) = 0.
Proof.
  reflexivity.
Qed.

(**
  [capacity_nil_seq] computes the [RSE.capacity] of a nil frozen byte slice.
*)
Lemma capacity_nil_seq :
  RSE.capacity (GoSlices.seq_of (Some (Memory.InterfaceValue None))) = 0.
Proof.
  reflexivity.
Qed.

(**
  [shift_nonneg_left] evaluates a left word shift directly when the operand is valid and
  the shift count is non-negative.

  Takes [word_val] ([Words.value]) which is the shifted word value.
  Takes [count] ([Z]) which is the non-negative bit shift count.
*)
Lemma shift_nonneg_left (word_val : Words.value) (count : Z) :
  Words.value_validb word_val = true ->
  0 <= count < 64 ->
  Operations.shift Operations.Left word_val count =
  Operations.ShiftValue
    (Words.of_Z (Words.value_kind word_val)
       (Z.shiftl (Words.value_integer word_val) count)).
Proof.
  intros Hvalid [Hnonneg Hlt].
  unfold Operations.shift, Operations.shift_integer.
  rewrite Hvalid.
  rewrite (proj2 (Z.ltb_ge count 0) Hnonneg).
  rewrite (proj2 (Z.ltb_lt count 64) Hlt).
  reflexivity.
Qed.

(**
  [x3_all_of_vc_h] discharges contracts, panic-freedom, and progress for a level-3
  ([GoStrings3]) function using heap-aware callee specifications [specs] so callers
  preserve heap-allocated value structs across calls.

  Takes [fn] ([GoEffects.func]) which is the exported entry function.
  Takes [pre] ([GoEffects.args -> Prop]) which is the entry precondition.
  Takes [post] ([GoEffects.args -> GoEffects.result -> Prop]) which is the entry
  postcondition.
  Takes [specs] ([string -> GoEffects.spec]) which supplies heap-aware specs for
  callees.
  Takes [invs] ([string -> E.env -> Memory.heap -> GoEffects.invariants]) which supplies
  loop invariants.
*)
Lemma x3_all_of_vc_h
    (fn : GoEffects.func)
    (pre : GoEffects.args -> Prop)
    (post : GoEffects.args -> GoEffects.result -> Prop)
    (specs : string -> GoEffects.spec)
    (invs : string -> E.env -> Memory.heap -> GoEffects.invariants) :
  GoEffects.check_function fn = true ->
  GoEffectsExt.program_vc_h (GoEffects.program fn)
    (EntryHeap.with_entry fn (fun args _ => pre args)
       (fun args _ results _ => post args results) specs)
    False true 3 invs (E.functions (GoEffects.program fn)) ->
  Triple.holds GoEffectsExt.returns_x3 fn pre post /\
  GoEffectsExt.never_panics_x3 fn pre /\
  GoEffectsExt.never_stuck_x3 fn pre.
Proof.
  intros Hcheck Hvc.
  set (specs' :=
         EntryHeap.with_entry fn (fun args _ => pre args)
           (fun args _ results _ => post args results) specs) in *.
  split; [| split].
  - intros args results Hpre Hrun.
    destruct (GoEffectsExt.returns_extend5 fn args results
                (GoEffectsExt.returns_extend4 fn args results Hrun))
      as (growth & vals & steps & final & final_heap & Hargs & Hsteps).
    destruct (E.prepare_function (GoEffects.program fn) (GoEffects.entry fn) [] vals)
      as [frame | err] eqn:Hprep.
    + apply (GoEffectsExt.safe_steps (GoEffects.program fn) specs' False true 3 invs
               (fun res _ => post args res) growth (GoEffectsExt.mode_strict 3)
               Hvc steps _ _ Hsteps).
      apply (EntryHeap.start_safe_with_heap fn specs' False true 3 invs _ args vals []);
        [ exact Hvc
        | exact Hargs
        | intros _; exists frame; exact Hprep
        | unfold specs'; rewrite EntryHeap.entry_here; exact Hpre
        | unfold specs'; rewrite EntryHeap.entry_here; cbn; auto ].
    + unfold E.start, E.start_with_heap in Hsteps.
      rewrite Hprep in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - intros args Hpre Hpan.
    destruct (GoEffectsExt.panics_extend5 fn args
                (GoEffectsExt.panics_extend4 fn args Hpan))
      as (growth & vals & steps & payload & final_heap & Hargs & Hsteps).
    destruct (E.prepare_function (GoEffects.program fn) (GoEffects.entry fn) [] vals)
      as [frame | err] eqn:Hprep.
    + apply (GoEffectsExt.safe_steps (GoEffects.program fn) specs' False true 3 invs
               (fun _ _ => True) growth (GoEffectsExt.mode_strict 3)
               Hvc steps _ _ Hsteps).
      apply (EntryHeap.start_safe_with_heap fn specs' False true 3 invs _ args vals []);
        [ exact Hvc
        | exact Hargs
        | intros _; exists frame; exact Hprep
        | unfold specs'; rewrite EntryHeap.entry_here; exact Hpre
        | cbn; auto ].
    + unfold E.start, E.start_with_heap in Hsteps.
      rewrite Hprep in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - intros args vals Hpre Hargs Htyped steps err final_heap Hsteps.
    apply (GoEffectsExt.safe_steps3 (GoEffects.program fn) specs' False true 3 invs
             (fun _ _ => True) SliceOps.go_growth (GoEffectsExt.mode_strict 3)
             Hvc steps _ _ eq_refl Hsteps).
    assert (Hprep : exists frame,
              E.prepare_function (GoEffects.program fn) (GoEffects.entry fn) [] vals =
              inl frame).
    { exact (GoEffects.prepare_entry fn args vals Hcheck Hargs Htyped). }
    apply (EntryHeap.start_safe_with_heap fn specs' False true 3 invs _ args vals []);
      [ exact Hvc
      | exact Hargs
      | intros _; exact Hprep
      | unfold specs'; rewrite EntryHeap.entry_here; exact Hpre
      | cbn; auto ].
Qed.

(**
  [contents_app_non_array] shows that appending a non-array heap object (such as a
  stack-allocated struct) leaves every byte-slice backing block's [SliceOps.contents]
  unchanged.

  Takes [heap] ([Memory.heap]) which is the initial memory heap.
  Takes [obj] ([Memory.object]) which is the appended non-array object.
  Takes [block] ([nat]) which is the queried backing block index.
*)
Lemma contents_app_non_array
    (heap : Memory.heap)
    (obj : Memory.object)
    (block : nat) :
  SliceOps.contents [obj] (Some 0%nat) = [] ->
  SliceOps.contents (heap ++ [obj])%list (Some block) =
  SliceOps.contents heap (Some block).
Proof.
  intros Hempty.
  unfold SliceOps.contents in *.
  destruct (Nat.ltb_spec block (List.length heap)) as [Hlt | Hge].
  - rewrite nth_error_app1 by exact Hlt.
    reflexivity.
  - rewrite nth_error_app2 by exact Hge.
    rewrite (proj2 (nth_error_None heap block) Hge).
    destruct (block - List.length heap)%nat as [| rest] eqn:Hdiff.
    + exact Hempty.
    + destruct rest; reflexivity.
Qed.

(**
  [rh_step_bounds] saturates the proof context with range bounds for byte lookups,
  signed 64-bit elements, little-endian decodes, shifts, and low-bit masks.
*)
Ltac rh_step_bounds :=
  unfold SliceOps.decode_endian in *;
  cbn [rev] in *;
  repeat match goal with
  | Hints : SliceOps.elems_in 0 256 ?xs |- context [nth ?k ?xs 0] =>
      match goal with
      | _ : 0 <= nth k xs 0 < 256 |- _ => fail 1
      | _ => pose proof (nth_elems_in_256 xs k Hints)
      end
  | Hints : SliceOps.elems_in 0 256 ?xs, _ : context [nth ?k ?xs 0] |- _ =>
      match goal with
      | _ : 0 <= nth k xs 0 < 256 |- _ => fail 1
      | _ => pose proof (nth_elems_in_256 xs k Hints)
      end
  | Hints : SliceOps.ints_ok ?xs |- context [nth ?k ?xs 0] =>
      match goal with
      | _ : - Core.int64_half <= nth k xs 0 < Core.int64_half |- _ => fail 1
      | _ => pose proof (SliceOps.ints_ok_nth xs k Hints)
      end
  | Hints : SliceOps.ints_ok ?xs, _ : context [nth ?k ?xs 0] |- _ =>
      match goal with
      | _ : - Core.int64_half <= nth k xs 0 < Core.int64_half |- _ => fail 1
      | _ => pose proof (SliceOps.ints_ok_nth xs k Hints)
      end
  | _ : context [SliceOps.decode_le SliceOps.EW16 ?bs] |- _ =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW16 bs < 65536 |- _ => fail 1
      | _ => pose proof (decode_le16_bounds bs)
      end
  | _ : context [SliceOps.decode_le SliceOps.EW32 ?bs] |- _ =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW32 bs < 4294967296 |- _ => fail 1
      | _ => pose proof (decode_le32_bounds bs)
      end
  | _ : context [SliceOps.decode_le SliceOps.EW64 ?bs] |- _ =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW64 bs < 18446744073709551616 |- _ => fail 1
      | _ => pose proof (decode_le64_bounds bs)
      end
  | |- context [SliceOps.decode_le SliceOps.EW16 ?bs] =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW16 bs < 65536 |- _ => fail 1
      | _ => pose proof (decode_le16_bounds bs)
      end
  | |- context [SliceOps.decode_le SliceOps.EW32 ?bs] =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW32 bs < 4294967296 |- _ => fail 1
      | _ => pose proof (decode_le32_bounds bs)
      end
  | |- context [SliceOps.decode_le SliceOps.EW64 ?bs] =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW64 bs < 18446744073709551616 |- _ => fail 1
      | _ => pose proof (decode_le64_bounds bs)
      end
  | _ : context [Z.shiftr ?x 32] |- _ =>
      match goal with
      | _ : 0 <= Z.shiftr x 32 < 4294967296 |- _ => fail 1
      | _ => pose proof (shiftr_bound32 x ltac:(lia))
      end
  | |- context [Z.shiftr ?x 32] =>
      match goal with
      | _ : 0 <= Z.shiftr x 32 < 4294967296 |- _ => fail 1
      | _ => pose proof (shiftr_bound32 x ltac:(lia))
      end
  | _ : context [Z.shiftr ?x 16] |- _ =>
      match goal with
      | _ : 0 <= Z.shiftr x 16 < 65536 |- _ => fail 1
      | _ => pose proof (shiftr_bound16 x ltac:(lia))
      end
  | |- context [Z.shiftr ?x 16] =>
      match goal with
      | _ : 0 <= Z.shiftr x 16 < 65536 |- _ => fail 1
      | _ => pose proof (shiftr_bound16 x ltac:(lia))
      end
  | _ : context [Z.land ?x 4294967295] |- _ =>
      match goal with
      | _ : 0 <= Z.land x 4294967295 < 4294967296 |- _ => fail 1
      | _ => pose proof (rh_land_bound32 x 4294967295 ltac:(lia) ltac:(lia))
      end
  | |- context [Z.land ?x 4294967295] =>
      match goal with
      | _ : 0 <= Z.land x 4294967295 < 4294967296 |- _ => fail 1
      | _ => pose proof (rh_land_bound32 x 4294967295 ltac:(lia) ltac:(lia))
      end
  | _ : context [Z.land ?x 65535] |- _ =>
      match goal with
      | _ : 0 <= Z.land x 65535 < 65536 |- _ => fail 1
      | _ => pose proof (land_bound16 x ltac:(lia))
      end
  | |- context [Z.land ?x 65535] =>
      match goal with
      | _ : 0 <= Z.land x 65535 < 65536 |- _ => fail 1
      | _ => pose proof (land_bound16 x ltac:(lia))
      end
  | _ : context [Z.shiftr ?x 6] |- _ =>
      match goal with
      | _ : 0 <= Z.shiftr x 6 < 4294967296 |- _ => fail 1
      | _ => pose proof (shiftr_u32_bounds x 6 ltac:(lia) ltac:(lia))
      end
  | |- context [Z.shiftr ?x 6] =>
      match goal with
      | _ : 0 <= Z.shiftr x 6 < 4294967296 |- _ => fail 1
      | _ => pose proof (shiftr_u32_bounds x 6 ltac:(lia) ltac:(lia))
      end
  | _ : context [Z.land ?x 63] |- _ =>
      match goal with
      | _ : 0 <= Z.land x 63 < 64 |- _ => fail 1
      | _ => pose proof (land_bound63 x ltac:(lia))
      end
  | |- context [Z.land ?x 63] =>
      match goal with
      | _ : 0 <= Z.land x 63 < 64 |- _ => fail 1
      | _ => pose proof (land_bound63 x ltac:(lia))
      end
  | _ : context [Z.shiftl 1 ?s] |- _ =>
      match goal with
      | _ : 0 <= Z.shiftl 1 s < 18446744073709551616 |- _ => fail 1
      | _ => pose proof (shiftl1_u64_bounds s ltac:(lia))
      end
  | |- context [Z.shiftl 1 ?s] =>
      match goal with
      | _ : 0 <= Z.shiftl 1 s < 18446744073709551616 |- _ => fail 1
      | _ => pose proof (shiftl1_u64_bounds s ltac:(lia))
      end
  end.

(**
  [bool_eqb_false_false] converts [Bool.eqb flag false = false] into [flag = true]
  without case splitting.

  Takes [flag] ([bool]) which is the tested boolean expression.
*)
Lemma bool_eqb_false_false (flag : bool) :
  Bool.eqb flag false = false ->
  flag = true.
Proof.
  destruct flag; [reflexivity | discriminate].
Qed.

(**
  [bool_eqb_false_true] converts [Bool.eqb flag false = true] into [flag = false]
  without case splitting.

  Takes [flag] ([bool]) which is the tested boolean expression.
*)
Lemma bool_eqb_false_true (flag : bool) :
  Bool.eqb flag false = true ->
  flag = false.
Proof.
  destruct flag; [discriminate | reflexivity].
Qed.

(**
  [bool_eqb_true_false] converts [Bool.eqb flag true = false] into [flag = false]
  without case splitting.

  Takes [flag] ([bool]) which is the tested boolean expression.
*)
Lemma bool_eqb_true_false (flag : bool) :
  Bool.eqb flag true = false ->
  flag = false.
Proof.
  destruct flag; [discriminate | reflexivity].
Qed.

(**
  [bool_eqb_true_true] converts [Bool.eqb flag true = true] into [flag = true] without
  case splitting.

  Takes [flag] ([bool]) which is the tested boolean expression.
*)
Lemma bool_eqb_true_true (flag : bool) :
  Bool.eqb flag true = true ->
  flag = true.
Proof.
  destruct flag; [reflexivity | discriminate].
Qed.

(**
  [rh_bool_full] reflects integer, natural, and Boolean comparisons and connectives in
  hypotheses and the goal into propositional form for [lia].
*)
Ltac rh_bool_full :=
  repeat match goal with
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%Z = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _)%Z = false |- _ => apply Z.ltb_ge in H
  | H : (_ =? _)%Z = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _)%Z = false |- _ => apply Z.eqb_neq in H
  | H : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in H
  | H : (_ <=? _)%nat = false |- _ => apply Nat.leb_gt in H
  | H : Bool.eqb _ false = true |- _ => apply bool_eqb_false_true in H
  | H : Bool.eqb _ false = false |- _ => apply bool_eqb_false_false in H
  | H : Bool.eqb _ true = true |- _ => apply bool_eqb_true_true in H
  | H : Bool.eqb _ true = false |- _ => apply bool_eqb_true_false in H
  | H : (_ && _)%bool = true |- _ => apply Bool.andb_true_iff in H; destruct H
  | H : (_ && _)%bool = false |- _ => apply Bool.andb_false_iff in H; destruct H
  | H : (_ || _)%bool = true |- _ => apply Bool.orb_true_iff in H; destruct H
  | H : (_ || _)%bool = false |- _ => apply Bool.orb_false_iff in H; destruct H
  | H : negb _ = true |- _ => apply Bool.negb_true_iff in H
  | H : negb _ = false |- _ => apply Bool.negb_false_iff in H
  | |- (_ <=? _)%Z = true => apply Z.leb_le
  | |- (_ <=? _)%Z = false => apply Z.leb_gt
  | |- (_ <? _)%Z = true => apply Z.ltb_lt
  | |- (_ <? _)%Z = false => apply Z.ltb_ge
  | |- (_ =? _)%Z = true => apply Z.eqb_eq
  | |- (_ =? _)%Z = false => apply Z.eqb_neq
  | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
  | |- (_ || _)%bool = false => apply Bool.orb_false_iff; split
  | |- negb _ = true => apply Bool.negb_true_iff
  | |- negb _ = false => apply Bool.negb_false_iff
  end.

(**
  [rh_norm_goal] eliminates in-range [Words.normalize] and [Core.normalize64] wrappers
  from the goal after reflecting Booleans and gathering bounds.
*)
Ltac rh_norm_goal :=
  rh_bool_full;
  rh_step_bounds;
  repeat match goal with
  | |- context [Words.normalize Words.Uint64 ?z] =>
      rewrite (rh_normalize_uint64_id z)
        by (unfold Core.int64_half, Words.uint32_modulus, Words.uint64_modulus in *; lia)
  | |- context [Words.normalize Words.Uint32 ?z] =>
      rewrite (rh_normalize_uint32_id z)
        by (unfold Core.int64_half, Words.uint32_modulus, Words.uint64_modulus in *; lia)
  | |- context [Core.normalize64 ?z] =>
      rewrite (Core.normalize64_identity z)
        by (unfold Core.signed64, Core.int64_half, Words.uint32_modulus,
                   Words.uint64_modulus in *; lia)
  end.

(**
  [rh_unfold_sem] unfolds GoSlices, GoStrings3, and GoEffects specification accessors
  and rewrites known register lookups across hypotheses and the goal.
*)
Ltac rh_unfold_sem :=
  cbn [GoEffects.spec_post GoEffects.Spec GoSlices.HSpec
       EntryHeap.with_entry GoEffects.with_entry] in *;
  unfold GoSlices.int, GoSlices.bool, GoSlices.result_int, GoSlices.result_bool,
         GoSlices.result_int_at, GoSlices.result_bool_at, GoSlices.result_seq,
         GoSlices.result_seq_at, GoSlices.hseq, GoSlices.vseq, GoSlices.vfield,
         GoStrings3.int, GoStrings3.bool, GoStrings3.result_int, GoStrings3.result_bool,
         GoStrings3.result_int_at, GoStrings3.result_bool_at in *;
  unfold GoEffects.int, GoEffects.bool, GoEffects.result_int, GoEffects.result_bool in *;
  unfold GoEffects.result_int_at, GoEffects.result_bool_at in *;
  cbn beta in *;
  change (@GoEffects.H.lookup) with (@EntryHeap.H.lookup) in *;
  repeat match goal with
  | Hlu : EntryHeap.H.lookup ?k ?a = Some ?v |- context [EntryHeap.H.lookup ?k ?a] =>
      rewrite Hlu
  | Hlu : EntryHeap.H.lookup ?k ?a = Some ?v,
    Hp  : context [EntryHeap.H.lookup ?k ?a] |- _ =>
      rewrite Hlu in Hp
  | Hlu : H.lookup ?k ?a = Some ?v |- context [H.lookup ?k ?a] =>
      rewrite Hlu
  | Hlu : H.lookup ?k ?a = Some ?v, Hp : context [H.lookup ?k ?a] |- _ =>
      rewrite Hlu in Hp
  end;
  cbn [nth nth_error] in *;
  unfold GoEffects.int_of, GoEffects.bool_of in *;
  cbn [Words.value_integer] in *.

(**
  [rh_unpack_pre] unfolds an entry precondition [pre], splits top-level conjunctions,
  and simplifies semantic register lookups with [rh_unfold_sem].

  Takes [pre] which is the named precondition predicate to unfold.
*)
Ltac rh_unpack_pre pre :=
  cbn [GoEffects.spec_pre GoEffects.Spec GoSlices.HSpec
       EntryHeap.with_entry GoEffects.with_entry] in *;
  unfold pre in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end;
  rh_unfold_sem.

(**
  [rh_valid_close] closes scalar, word, interface, and [same_shape] validity side
  conditions generated during symbolic stepping.
*)
Ltac rh_valid_close :=
  try match goal with |- true = _ => symmetry end;
  repeat match goal with |- (_ && _)%bool = true => apply Bool.andb_true_iff; split end;
  try reflexivity;
  try assumption;
  try (eapply valid_of_typed_interface; assumption);
  try apply SliceOps.value_of_valid;
  try apply SliceOps.frozen_valid;
  try apply SliceOps.value_of_typed;
  try apply SliceOps.frozen_typed;
  try apply GoEffectsExt.value_valid_word_normalize_ext;
  try apply GoEffectsExt.value_valid_bool_ext;
  try apply GoEffectsExt.value_valid_scalar64_ext;
  try apply GoEffectsExt.value_validb_normalize_ext;
  try (apply SliceOps.cword_valid;
       first [reflexivity | apply GoEffectsExt.value_validb_normalize_ext]);
  try (rh_step_bounds;
       apply GoEffectsExt.scalar_valid_int64_ext;
       unfold Core.int64_half in *;
       lia);
  try (rh_step_bounds;
       apply Words.value_validb_true_iff;
       unfold Words.in_range, Words.lower_bound, Words.upper_bound;
       cbn [Words.value_kind Words.value_integer];
       unfold Words.uint32_modulus, Words.uint64_modulus, Core.int64_half in *;
       lia);
  try (apply same_shape_interface;
       first [ assumption
             | reflexivity
             | apply SliceOps.value_of_typed
             | apply SliceOps.frozen_typed ]);
  try (apply same_shape_word; assumption).

(**
  [rh_values_match_close] discharges [H.values_match] typing obligations by splitting
  across parameter lists and closing each element with [rh_valid_close].
*)
Ltac rh_values_match_close :=
  repeat match goal with
  | |- H.values_match (?v :: ?vs) (?t :: ?ts) = true =>
      change ((Memory.typed t v && H.values_match vs ts)%bool = true);
      apply Bool.andb_true_iff;
      split
  | |- H.values_match [] [] = true => reflexivity
  end;
  cbn [Memory.typed Words.typed Words.kind_eqb Words.value_kind Words.value_integer andb];
  repeat rewrite ?GoEffectsExt.value_validb_normalize_ext;
  rh_valid_close.

(**
  [rh_open_entry_fn] unfolds a level-5 [GoEffectsExt.fn_vc_h] verification condition,
  unpacks argument lookups and parameter typing, and exposes the entry precondition.

  Takes [b] which is the lowered function bundle definition.
  Takes [ep] which is the entry program definition.
*)
Ltac rh_open_entry_fn b ep :=
  unfold GoEffectsExt.fn_vc_h, EntryHeap.with_entry;
  unfold b, GoSlices.mk_func;
  cbn [E.parameters E.function_results E.body E.result_slots
       GoEffects.entry GoEffects.spec_pre];
  repeat match goal with
  | |- context [String.eqb ?s1 ?s2] =>
      let r := eval vm_compute in (String.eqb s1 s2) in
      replace (String.eqb s1 s2) with r by (vm_compute; reflexivity)
  end;
  cbn [GoEffects.spec_pre];
  split; [reflexivity |];
  intros a vals rho0 Hargs Hprep h Hpre;
  cbn [GoEffects.spec_pre] in Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  repeat match type of Hargs with
  | context [H.lookup ?k a] =>
      let v := fresh "arg" in
      let Hlu := fresh "Hlu" in
      destruct (H.lookup k a) as [v |] eqn:Hlu;
      [cbn [option_map] in Hargs | discriminate Hargs]
  end;
  injection Hargs as <-;
  unfold E.prepare_function, b, GoSlices.mk_func, ep in Hprep;
  cbn -[H.values_match E.function_metadata_valid] in Hprep;
  match type of Hprep with
  | context [E.function_metadata_valid ?p ?f] =>
      replace (E.function_metadata_valid p f) with true in Hprep by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  change (H.values_match [] []) with true in Hprep;
  cbn -[H.values_match] in Hprep;
  let Hvm := fresh "Hvm" in
  match type of Hprep with
  | context [H.values_match ?vs ?ts] =>
      destruct (H.values_match vs ts) eqn:Hvm; [| discriminate Hprep]
  end;
  cbn [H.values_match] in Hprep;
  inversion Hprep;
  subst;
  clear Hprep;
  repeat match goal with
  | Hm : H.values_match (?v :: ?vs) (?t :: ?ts) = true |- _ =>
      change ((Memory.typed t v && H.values_match vs ts)%bool = true) in Hm;
      apply Bool.andb_true_iff in Hm;
      let Ht := fresh "Hty" in
      destruct Hm as [Ht Hm]
  end;
  unfold Core.int64_half in *;
  repeat match goal with
  | Ht : Memory.typed (Memory.Scalar Core.TInt) ?v = true |- _ =>
      is_var v;
      let z := fresh "z" in
      let Hv := fresh "Hval" in
      destruct (EntryHeap.typed_int_inv v Ht) as [z [-> Hv]];
      clear Ht;
      unfold Memory.scalar_valid in Hv;
      rh_bool_to_prop
  | Ht : Memory.typed (Memory.Scalar Core.TBool) ?v = true |- _ =>
      is_var v;
      let b0 := fresh "b" in
      destruct (EntryHeap.typed_bool_inv v Ht) as [b0 ->];
      clear Ht
  | Ht : Memory.typed (Memory.Word ?k) ?v = true |- _ =>
      is_var v;
      let w := fresh "w" in
      let Hv := fresh "Hval" in
      destruct (EntryHeap.typed_word_inv k v Ht) as [w [-> Hv]];
      clear Ht;
      apply Words.validb_true_iff in Hv;
      unfold Words.in_range, Words.lower_bound, Words.upper_bound,
             Words.uint32_modulus, Words.uint64_modulus in Hv;
      cbn in Hv
  end;
  unfold Core.int64_half in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end;
  unfold GoSlices.int, GoSlices.bool, GoSlices.hseq, GoSlices.vseq,
         GoEffects.int, GoEffects.bool in *;
  repeat match goal with
  | Hlu : H.lookup ?k ?a = Some ?v, Hp : context [H.lookup ?k ?a] |- _ =>
      rewrite Hlu in Hp;
      cbn [GoEffects.int_of GoEffects.bool_of Words.value_integer] in Hp
  end.

(**
  [rh_open_entry_fn0] unfolds a pure level-0 or level-3 [GoEffectsExt.fn_vc]
  verification condition, unpacks argument lookups and parameter typing, and exposes
  the entry precondition.

  Takes [b] which is the lowered function bundle definition.
  Takes [ep] which is the entry program definition.
*)
Ltac rh_open_entry_fn0 b ep :=
  unfold GoEffectsExt.fn_vc, GoEffects.with_entry;
  unfold b;
  try unfold GoStrings3.mk_func;
  cbn [E.parameters E.function_results E.body E.result_slots
       GoEffects.entry GoEffects.spec_pre];
  repeat match goal with
  | |- context [String.eqb ?s1 ?s2] =>
      let r := eval vm_compute in (String.eqb s1 s2) in
      replace (String.eqb s1 s2) with r by (vm_compute; reflexivity)
  end;
  cbn [GoEffects.spec_pre];
  split; [reflexivity |];
  intros a vals rho0 Hargs Hprep h Hpre;
  cbn [GoEffects.spec_pre] in Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  repeat match type of Hargs with
  | context [H.lookup ?k a] =>
      let v := fresh "arg" in
      let Hlu := fresh "Hlu" in
      destruct (H.lookup k a) as [v |] eqn:Hlu;
      [cbn [option_map] in Hargs | discriminate Hargs]
  end;
  injection Hargs as <-;
  unfold E.prepare_function, b, ep in Hprep;
  try unfold GoStrings3.mk_func in Hprep;
  cbn -[H.values_match E.function_metadata_valid] in Hprep;
  match type of Hprep with
  | context [E.function_metadata_valid ?p ?f] =>
      replace (E.function_metadata_valid p f) with true in Hprep by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  change (H.values_match [] []) with true in Hprep;
  cbn -[H.values_match] in Hprep;
  let Hvm := fresh "Hvm" in
  match type of Hprep with
  | context [H.values_match ?vs ?ts] =>
      destruct (H.values_match vs ts) eqn:Hvm; [| discriminate Hprep]
  end;
  cbn [H.values_match] in Hprep;
  inversion Hprep;
  subst;
  clear Hprep;
  repeat match goal with
  | Hm : H.values_match (?v :: ?vs) (?t :: ?ts) = true |- _ =>
      change ((Memory.typed t v && H.values_match vs ts)%bool = true) in Hm;
      apply Bool.andb_true_iff in Hm;
      let Ht := fresh "Hty" in
      destruct Hm as [Ht Hm]
  end;
  unfold Core.int64_half in *;
  repeat match goal with
  | Ht : Memory.typed (Memory.Scalar Core.TInt) ?v = true |- _ =>
      is_var v;
      let z := fresh "z" in
      let Hv := fresh "Hval" in
      destruct (EntryHeap.typed_int_inv v Ht) as [z [-> Hv]];
      clear Ht;
      unfold Memory.scalar_valid in Hv;
      rh_bool_to_prop
  | Ht : Memory.typed (Memory.Scalar Core.TBool) ?v = true |- _ =>
      is_var v;
      let b0 := fresh "b" in
      destruct (EntryHeap.typed_bool_inv v Ht) as [b0 ->];
      clear Ht
  | Ht : Memory.typed (Memory.Word ?k) ?v = true |- _ =>
      is_var v;
      let w := fresh "w" in
      let Hv := fresh "Hval" in
      destruct (EntryHeap.typed_word_inv k v Ht) as [w [-> Hv]];
      clear Ht;
      apply Words.validb_true_iff in Hv;
      unfold Words.in_range, Words.lower_bound, Words.upper_bound,
             Words.uint32_modulus, Words.uint64_modulus in Hv;
      cbn in Hv
  end;
  unfold Core.int64_half in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end;
  unfold GoEffects.int, GoEffects.bool in *;
  repeat match goal with
  | Hlu : H.lookup ?k ?a = Some ?v, Hp : context [H.lookup ?k ?a] |- _ =>
      rewrite Hlu in Hp;
      cbn [GoEffects.int_of GoEffects.bool_of Words.value_integer] in Hp
  end.

(**
  [rh_split_slice_reg] splits every [GoSlices.slice_reg] hypothesis into either a
  backing block header with capacity and element bounds or a nil slice.
*)
Ltac rh_split_slice_reg :=
  repeat match goal with
  | Hlu : H.lookup ?name ?a = Some ?v, Hreg : GoSlices.slice_reg ?h ?a ?name |- _ =>
      let Hinv := fresh "Hsr" in
      pose proof (rh_entry_slice_reg_inv h a name v Hlu Hreg) as Hinv;
      clear Hreg;
      let b := fresh "b" in
      let o := fresh "o" in
      let l := fresh "l" in
      let c := fresh "c" in
      let Hhdr := fresh "Hhdr" in
      let Hcap := fresh "Hcap" in
      let Hints := fresh "Hints" in
      let Hle := fresh "Hle" in
      let Hlt := fresh "Hlt" in
      destruct Hinv as [(b & o & l & c & Hhdr & Hcap & Hints & Hle & Hlt) | [Hhdr ->]]
  end;
  unfold Core.int64_half in *;
  repeat match goal with
  | Hlu : H.lookup ?name ?a = Some ?v,
    Hhdr : SliceOps.hdr_opt ?v = Some (?b, _, _, _),
    Hin : GoSlices.slice_in ?h ?a ?name ?lo ?hi |- _ =>
      unfold GoSlices.slice_in, SliceOps.hin in Hin;
      rewrite Hlu, Hhdr in Hin
  end;
  rh_entry_slice;
  rh_slice_bounds.

(**
  [rh_split_vslice_reg] splits every [GoSlices.vslice_reg] hypothesis into either a
  backing block header with capacity bounds or a nil slice.
*)
Ltac rh_split_vslice_reg :=
  repeat match goal with
  | Hlu : H.lookup ?name ?a = Some ?v, Hreg : GoSlices.vslice_reg ?h ?a ?name |- _ =>
      let Hinv := fresh "Hvsr" in
      pose proof (vslice_reg_inv h a name v Hlu Hreg) as Hinv;
      clear Hreg;
      let b := fresh "b" in
      let o := fresh "o" in
      let l := fresh "l" in
      let c := fresh "c" in
      let Hhdr := fresh "Hhdr" in
      let Hcap := fresh "Hcap" in
      let Hle := fresh "Hle" in
      let Hlt := fresh "Hlt" in
      destruct Hinv as [(b & o & l & c & Hhdr & Hcap & Hle & Hlt) | [Hhdr ->]]
  end;
  rh_entry_slice;
  rh_slice_bounds.

(**
  [rh_step_prune] attempts to close an unreachable branch by deriving a contradiction
  from slice bounds, reflected Booleans, word normalisation, and [lia].
*)
Ltac rh_step_prune :=
  try solve
  [ exfalso;
    unfold SliceOps.in_range, Core.int64_half,
           Words.uint32_modulus, Words.uint64_modulus in *;
    rh_slice_bounds;
    rh_bool_full;
    rh_step_bounds;
    rewrite ?Nat.leb_le, ?Nat.leb_gt in *;
    try rh_word_normalize;
    lia ].

(**
  [rh_step_eval] simplifies expression evaluation subgoals produced by stepping
  statements and discharges embedded validity checks.
*)
Ltac rh_step_eval :=
  cbn [E.lower_expr E.eval_values E.eval_expr H.eval_expr H.lookup String.eqb Ascii.eqb
       Bool.eqb Core.eval_bin E.eval_word_bin Words.typed Words.value_eqb Words.kind_eqb
       Words.value_kind Words.value_integer Words.of_Z option_map];
  rewrite ?SliceOps.cword_kind;
  repeat match goal with
  | |- context [Words.value_validb ?v] =>
      replace (Words.value_validb v) with true by rh_valid_close
  | |- context [Memory.scalar_valid ?k ?z] =>
      replace (Memory.scalar_valid k z) with true by rh_valid_close
  end;
  cbn [Words.kind_eqb andb orb option_map];
  reflexivity.

(**
  [rh_step_assign_local] discharges [StringOps4.assign_local] and [H.assign_local]
  subgoals by simplifying register updates and closing validity and shape checks.
*)
Ltac rh_step_assign_local :=
  unfold StringOps4.assign_local, H.assign_local;
  cbn [H.lookup H.update String.eqb Ascii.eqb Bool.eqb Memory.value_valid
       Words.of_Z Words.value_kind Words.value_integer Words.kind_eqb
       Words.value_validb Memory.scalar_valid H.same_shape StringOps4.H.same_shape
       StringOps4.reassignable];
  rewrite ?SliceOps.cword_kind;
  repeat match goal with
  | |- context [Memory.value_valid ?v] =>
      replace (Memory.value_valid v) with true by rh_valid_close
  | |- context [H.same_shape ?v1 ?v2] =>
      replace (H.same_shape v1 v2) with true by rh_valid_close
  | |- context [StringOps4.H.same_shape ?v1 ?v2] =>
      replace (StringOps4.H.same_shape v1 v2) with true by rh_valid_close
  | |- context [Words.value_validb ?v] =>
      replace (Words.value_validb v) with true by rh_valid_close
  | |- context [Memory.scalar_valid ?k ?z] =>
      replace (Memory.scalar_valid k z) with true by rh_valid_close
  end;
  cbn [orb andb];
  reflexivity.

(**
  [rh_step_numeric_eval] evaluates a [Numeric.eval] subgoal, discharging word validity
  and stripping in-range integer normalisations.
*)
Ltac rh_step_numeric_eval :=
  unfold Numeric.eval, Numeric.lift_word, Numeric.integer, Numeric.converted,
    Operations.eval_binary, Operations.eval_unary, Operations.shift, Operations.compare,
    Operations.compatible, Words.of_Z, Words.kind_eqb;
  cbn -[Words.value_validb Memory.scalar_valid Words.normalize Core.normalize64
        SliceOps.cword SliceOps.contents SliceOps.vcontents SliceOps.elements
        SliceOps.segment SliceOps.decode_le SliceOps.decode_endian
        Z.shiftl Z.shiftr Z.land Z.lor Z.lxor Z.ldiff Z.lnot];
  rewrite ?SliceOps.cword_kind, ?GoEffectsExt.value_validb_normalize_ext;
  repeat match goal with
  | |- context [Words.value_validb ?v] =>
      replace (Words.value_validb v) with true by rh_valid_close
  | |- context [Memory.scalar_valid ?k ?z] =>
      replace (Memory.scalar_valid k z) with true by rh_valid_close
  end;
  cbn -[Words.normalize Core.normalize64 SliceOps.cword SliceOps.contents
        SliceOps.vcontents SliceOps.elements SliceOps.segment SliceOps.decode_le
        SliceOps.decode_endian Z.shiftl Z.shiftr Z.land Z.lor Z.lxor Z.ldiff Z.lnot];
  rh_norm_goal;
  reflexivity.

(**
  [rh_step_place] resolves a heap place expression to its concrete [H.Address] by
  unfolding place-lowering helpers and discharging word validity side conditions.
*)
Ltac rh_step_place :=
  unfold E.heap_program;
  try match goal with
  | |- context [E.types ?p] =>
      let t := eval vm_compute in (E.types p) in
      change (E.types p) with t
  end;
  repeat progress (
    unfold Memory.field_address, Memory.address_at, Memory.append_address,
           Memory.load, Memory.type_at, Memory.bind, H.checked_address, Words.of_Z;
    cbn [E.lower_place E.lower_expr E.eval_expr H.resolve_place H.eval_expr H.lookup
         H.types E.types Memory.type_path Memory.child_type Memory.type_field_read
         Memory.with_value Memory.Object Memory.object_type Memory.object_value
         Memory.object_origin Memory.type_equal Memory.typed Memory.zero Memory.read_path
         Memory.child_read Memory.field_read Words.typed Words.kind_eqb
         Words.value_kind Words.value_integer String.eqb Ascii.eqb Bool.eqb
         app option_map fst snd andb orb];
    try rewrite nth_error_app_last;
    try rewrite nth_error_app2_first;
    try rewrite nth_error_app2_second;
    repeat match goal with
    | |- context [Words.value_validb ?v] =>
        replace (Words.value_validb v) with true by rh_valid_close
    | |- context [Memory.scalar_valid ?k ?z] =>
        replace (Memory.scalar_valid k z) with true by rh_valid_close
    end);
  reflexivity.

(**
  [rh_step_alloc] symbolically executes one [E.HAllocate], [E.HStore], or [E.HLoad]
  weakest-precondition goal at level 5 or level 0.
*)
Ltac rh_step_alloc :=
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HAllocate _ _) _ _ _ _ =>
      eapply wp_hallocate_single;
      [ cbn [E.types H.lookup String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | rh_step_assign_local
      | rewrite ?length_app_singleton;
        repeat progress cbn [GoEffects.on_normal Memory.zero map fst snd Words.of_Z] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HStore _ _) _ _ _ _ =>
      eapply wp_hstore_single;
      [ rh_step_eval
      | rh_step_place
      | unfold Memory.store;
        repeat progress (
          try rewrite nth_error_app_last;
          try rewrite nth_error_app2_first;
          try rewrite nth_error_app2_second;
          cbn [Memory.with_value Memory.Object Memory.object_type Memory.object_value
               Memory.object_origin Memory.typed Memory.zero Memory.write_path
               Memory.child_read Memory.field_read Memory.child_write
               Memory.field_write Memory.bind Words.typed Words.kind_eqb
               Words.value_kind Words.value_integer Words.of_Z String.eqb Ascii.eqb
               Bool.eqb option_map fst snd andb orb];
          repeat match goal with
          | |- context [Words.value_validb ?v] =>
              replace (Words.value_validb v) with true by rh_valid_close
          | |- context [Memory.scalar_valid ?k ?z] =>
              replace (Memory.scalar_valid k z) with true by rh_valid_close
          end;
          try rewrite put_nth_app_last;
          try rewrite put_nth_app2_second);
        reflexivity
      | cbn [GoEffects.on_normal Memory.with_value Memory.Object
             Memory.object_type Memory.object_origin] ]
  | |- GoEffectsExt.wp _ _ _ _ 5 _ (E.HLoad _ _) _ _ _ _ =>
      eapply wp_hload_single;
      [ reflexivity
      | rh_step_place
      | unfold Memory.load;
        repeat progress (
          try rewrite nth_error_app_last;
          try rewrite nth_error_app2_first;
          try rewrite nth_error_app2_second;
          cbn [Memory.with_value Memory.Object Memory.object_type Memory.object_value
               Memory.object_origin Memory.typed Memory.zero Memory.read_path
               Memory.child_read Memory.field_read Words.typed Words.kind_eqb
               Words.value_kind Words.value_integer Words.of_Z String.eqb Ascii.eqb
               Bool.eqb option_map fst snd andb orb];
          repeat match goal with
          | |- context [Words.value_validb ?v] =>
              replace (Words.value_validb v) with true by rh_valid_close
          | |- context [Memory.scalar_valid ?k ?z] =>
              replace (Memory.scalar_valid k z) with true by rh_valid_close
          end);
        reflexivity
      | rh_step_assign_local
      | cbn [GoEffects.on_normal] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HLoad _ _) _ _ _ _ =>
      eapply wp_hload0_single;
      [ reflexivity
      | rh_step_place
      | unfold Memory.load;
        repeat progress (
          try rewrite nth_error_app_last;
          try rewrite nth_error_app2_first;
          try rewrite nth_error_app2_second;
          cbn [Memory.with_value Memory.Object Memory.object_type Memory.object_value
               Memory.object_origin Memory.typed Memory.zero Memory.read_path
               Memory.child_read Memory.field_read Words.typed Words.kind_eqb
               Words.value_kind Words.value_integer Words.of_Z String.eqb Ascii.eqb
               Bool.eqb option_map fst snd andb orb];
          repeat match goal with
          | |- context [Words.value_validb ?v] =>
              replace (Words.value_validb v) with true by rh_valid_close
          | |- context [Memory.scalar_valid ?k ?z] =>
              replace (Memory.scalar_valid k z) with true by rh_valid_close
          end);
        reflexivity
      | rh_step_assign_local
      | cbn [GoEffects.on_normal] ]
  end.

(**
  [rh_step_one] symbolically advances a [GoEffectsExt.wp] goal across one sequence,
  skip, assignment, numeric op, branch, return, or level-5 slice call.
*)
Ltac rh_step_one :=
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq _ _) _ _ _ _ =>
      apply wp_hseq_step
  | |- GoEffectsExt.wp _ _ _ _ _ _ E.HSkip _ _ _ _ =>
      apply wp_hskip_single;
      cbn [GoEffects.on_normal]
  | |- GoEffectsExt.wp _ _ _ _ 5 _ (E.HAssign _ _) _ _ _ _ =>
      eapply wp_hassign_single;
      [ reflexivity
      | rh_step_eval
      | rh_step_assign_local
      | cbn [GoEffects.on_normal] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HAssign _ _) _ _ _ _ =>
      eapply wp_hassign0_single;
      [ reflexivity
      | rh_step_eval
      | rh_step_assign_local
      | cbn [GoEffects.on_normal] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HNumeric _ _ _) _ _ _ _ =>
      eapply wp_hnumeric_single;
      [ rh_step_eval
      | rh_step_numeric_eval
      | rh_step_assign_local
      | cbn [GoEffects.on_normal] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HIf _ _ _) _ _ _ _ =>
      eapply wp_hif_single;
      [ rh_step_eval
      | match goal with
        | |- (if ?c then _ else _) =>
            let Hb := fresh "Hcond" in
            destruct c eqn:Hb;
            rh_bool_full;
            rh_step_prune
        end ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HReturn _) _ _ _ _ =>
      eapply wp_hreturn_single;
      [ rh_step_eval
      | cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
             EntryHeap.with_entry GoEffects.with_entry] ]
  | |- GoEffectsExt.wp _ _ _ _ 5 _ (E.HCall _ _ _) _ _ _ _ =>
      eapply wp_hcall_slice_single;
      [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | rh_step_eval
      | intro;
        repeat match goal with
        | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- context [SliceOps.hdr_opt ?v] =>
            rewrite H
        | |- context [SliceOps.hdr_raw
                        (SliceOps.value_of (SliceOps.Hdr (Some ?b) ?o ?l ?c))] =>
            change (SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some b) o l c)))
              with (SliceOps.Hdr (Some b) o l c)
        | |- context [SliceOps.hdr_raw (Memory.InterfaceValue None)] =>
            change (SliceOps.hdr_raw (Memory.InterfaceValue None)) with SliceOps.nil_hdr
        | |- context [SliceOps.conform (Memory.Leaf (Core.VBool ?b)) ?w] =>
            rewrite (SliceOps.conform_bool_eq b w)
        | |- context [SliceOps.conform (Memory.WordValue ?k) ?w] =>
            rewrite (SliceOps.conform_word_eq k w)
        | _ =>
            progress cbn [SliceOps.eval SliceOps.veval SliceOps.hdr_raw SliceOps.hdr_opt
                          SliceOps.nil_hdr SliceOps.len SliceOps.cap SliceOps.off SliceOps.blk
                          SliceOps.elements SliceOps.in_range SliceOps.reslice
                          SliceOps.endian_size SliceOps.endian_word_kind SliceOps.vint
                          SliceOps.arg_len SliceOps.arg_backing SliceOps.vargs
                          Words.of_Z Memory.zero]
        | |- context [if ?c then _ else _] =>
            let Hb := fresh "Hchk" in
            destruct c eqn:Hb;
            rh_bool_full;
            try match goal with
            | |- match SliceOps.Panic _ with _ => _ end => change False
            end;
            rh_step_prune
        end;
        rh_norm_goal;
        try (erewrite assign_results_one by rh_step_assign_local);
        cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results GoEffects.on_normal] ]
  end.

(**
  [rh_step_str3] symbolically executes one [StringOps3] intrinsic call goal and poses
  byte-range bounds for any resulting [StringOps3.and8] expression.
*)
Ltac rh_step_str3 :=
  eapply wp_hcall_str3_single;
  [ cbn [SliceOps.slice_call String.eqb Ascii.eqb Bool.eqb]; reflexivity
  | cbn [StringOps3.string_call StringOps3.intrinsic String.eqb Ascii.eqb Bool.eqb];
    reflexivity
  | reflexivity
  | cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb]; reflexivity
  | cbn [StringOps3.eval StringOps3.byte_binary StringOps3.vint
         GoEffectsExt.w_results Nat.leb];
    try match goal with
    | |- context [StringOps3.and8 ?x ?y] => pose proof (and8_bounds x y)
    end;
    try (erewrite assign_results_one by rh_step_assign_local);
    cbn [GoEffects.on_normal] ].

(**
  [rh_header_non_nil] uses the interface observation API to decide the
  slice entry guard. A nil interface cannot supply a registered header.
*)
Lemma rh_header_non_nil v b o l c :
  Memory.typed Memory.Interface v = true ->
  SliceOps.hdr_opt v = Some (b, o, l, c) ->
  exists tag payload, v = Memory.InterfaceValue (Some (tag, payload)).
Proof.
  intros Htyped Hhdr.
  destruct (InterfaceNull.defined v Htyped) as [[|] Hnull].
  - apply InterfaceNull.true_iff in Hnull.
    injection Hnull as Hv. rewrite Hv in Hhdr. discriminate.
  - apply InterfaceNull.false_iff in Hnull as (tag & payload & Hv).
    exists tag, payload. now injection Hv.
Qed.

(**
  [rh_prepare_owned_slice] distinguishes nil and non-nil input slices.
  A non-nil slice acquires the same block, offset, length and capacity
  when the entry guard calls [#slice.own].
*)
Ltac rh_prepare_owned_slice :=
  rh_split_slice_reg;
  try match goal with
  | Hhdr : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c),
    Hty : Memory.typed Memory.Interface ?v = true |- _ =>
      destruct (rh_header_non_nil v b o l c Hty Hhdr) as (tag & payload & ->)
  end.

(** [rh_note_owned_header] records the header that ownership preserves. *)
Ltac rh_note_owned_header :=
  try match goal with
  | Hhdr : SliceOps.hdr_opt ?v = Some (?base, ?off, ?len, ?cap) |- _ =>
      pose proof (SliceOps.hdr_opt_value_of base off len cap ltac:(lia) ltac:(lia)) as Howned
  end.

(**
  [rh_step_slice_entry] evaluates a known nil check before ordinary steps.
  The checked expression decides the branch directly.
*)
Ltac rh_step_slice_entry :=
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HIf (E.EIsNil _) _ _) _ _ _ _ =>
      eapply wp_hif_single; [rh_step_eval | cbn beta iota]
  end.

(**
  [rh_decided_guard] converts an implication to the short-circuit form
  emitted by the Go front end when the antecedent is decidable.
*)
Lemma rh_decided_guard (P Q : Prop) :
  {P} + {~ P} -> (P -> Q) -> ~ P \/ P /\ Q.
Proof.
  intros [Hp | Hnp] H.
  - right. split; [exact Hp | exact (H Hp)].
  - left. exact Hnp.
Qed.
