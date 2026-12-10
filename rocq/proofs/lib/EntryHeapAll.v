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
Import ListNotations.
Open Scope Z_scope.

(**
  [entry_all_of_vc] discharges contract satisfaction, panic-freedom, and progress for an
  [EntryHeap] function from a single level-5 verification condition.

  Takes [func] which is the entry Go function under verification.
  Takes [pre] which is the heap-aware entry precondition.
  Takes [post] which is the heap-aware entry postcondition.
  Takes [specs] which maps helper function names to their specifications.
  Takes [invs] which supplies loop invariants for the program.
*)
Lemma entry_all_of_vc func pre post specs invs :
  GoEffects.check_function func = true ->
  GoEffectsExt.program_vc_h (GoEffects.program func)
    (EntryHeap.with_entry func pre post specs)
    False true 5 invs (E.functions (GoEffects.program func)) ->
  EntryHeap.holds func pre post /\
  EntryHeap.never_panics func pre /\
  EntryHeap.never_stuck func pre.
Proof.
  intros Hcheck Hvc.
  split; [| split].
  - intros args initial_heap result final_heap Hpre
      (growth & vals & step_count & final_state & Hargs & Hsteps).
    set (specs' := EntryHeap.with_entry func pre post specs) in *.
    destruct (E.prepare_function (GoEffects.program func) (GoEffects.entry func) [] vals)
      as [frame | err] eqn:Hprepared.
    + apply (GoEffectsExt.safe_steps (GoEffects.program func) specs' False true 5 invs
        (post args initial_heap) growth (GoEffectsExt.mode5 true) Hvc
        step_count _ _ Hsteps).
      apply (EntryHeap.start_safe_with_heap func specs' False true 5 invs _
        args vals initial_heap).
      * exact Hvc.
      * exact Hargs.
      * intros _.
        exists frame.
        exact Hprepared.
      * unfold specs'.
        rewrite EntryHeap.entry_here.
        exact Hpre.
      * unfold specs'.
        rewrite EntryHeap.entry_here.
        cbn.
        auto.
    + unfold E.start_with_heap in Hsteps.
      rewrite Hprepared in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - intros growth args vals initial_heap Hpre Hargs step_count payload final_heap Hsteps.
    set (specs' := EntryHeap.with_entry func pre post specs) in *.
    destruct (E.prepare_function (GoEffects.program func) (GoEffects.entry func) [] vals)
      as [frame | err] eqn:Hprepared.
    + apply (GoEffectsExt.safe_steps (GoEffects.program func) specs' False true 5 invs
        (fun _ _ => True) growth (GoEffectsExt.mode5 true) Hvc step_count _ _ Hsteps).
      apply (EntryHeap.start_safe_with_heap func specs' False true 5 invs _
        args vals initial_heap).
      * exact Hvc.
      * exact Hargs.
      * intros _.
        exists frame.
        exact Hprepared.
      * unfold specs'.
        rewrite EntryHeap.entry_here.
        exact Hpre.
      * cbn.
        auto.
    + unfold E.start_with_heap in Hsteps.
      rewrite Hprepared in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - exact (EntryHeap.nostuck_of_vc func pre post False specs invs Hcheck Hvc).
Qed.

(**
  [x3_all_of_vc] discharges contract satisfaction, panic-freedom, and progress for a
  level-3 [GoStrings3] function from a single verification condition.

  Takes [func] which is the entry Go function under verification.
  Takes [pre] which is the pure entry precondition.
  Takes [post] which is the pure entry postcondition.
  Takes [specs] which maps helper function names to their specifications.
  Takes [invs] which supplies loop invariants for the program.
*)
Lemma x3_all_of_vc func pre post specs invs :
  GoEffects.check_function func = true ->
  GoEffectsExt.program_vc (GoEffects.program func)
    (GoEffects.with_entry func pre post specs)
    False true 3 invs (E.functions (GoEffects.program func)) ->
  Triple.holds GoEffectsExt.returns_x3 func pre post /\
  GoEffectsExt.never_panics_x3 func pre /\
  GoEffectsExt.never_stuck_x3 func pre.
Proof.
  intros Hcheck Hvc.
  split; [| split].
  - intros args result Hpre Hret.
    destruct (GoEffectsExt.returns_extend5 func args result
        (GoEffectsExt.returns_extend4 func args result Hret))
      as (growth & vals & step_count & final_state & final_heap & Hargs & Hsteps).
    set (specs' := GoEffects.with_entry func pre post specs) in *.
    assert (Hspec : specs' (GoEffects.entry func) = GoEffects.Spec pre post) by
      (unfold specs', GoEffects.with_entry; now rewrite String.eqb_refl).
    destruct (E.prepare_function (GoEffects.program func) (GoEffects.entry func) [] vals)
      as [frame | err] eqn:Hprepared.
    + apply (GoEffectsExt.safe_steps (GoEffects.program func) specs' False true 3
        (GoEffects.lift_invs invs) (fun ret_val _ => post args ret_val) growth
        (GoEffectsExt.mode_strict 3)
        (GoEffectsExt.program_vc_lift _ _ _ _ _ _ _ Hvc) step_count _ _ Hsteps).
      apply (GoEffectsExt.start_safe func specs' False true 3 invs _ args vals).
      * exact Hvc.
      * exact Hargs.
      * intros _.
        exists frame.
        exact Hprepared.
      * rewrite Hspec.
        exact Hpre.
      * rewrite Hspec.
        cbn.
        auto.
    + unfold E.start, E.start_with_heap in Hsteps.
      rewrite Hprepared in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - intros args Hpre Hpanic.
    destruct (GoEffectsExt.panics_extend5 func args
        (GoEffectsExt.panics_extend4 func args Hpanic))
      as (growth & vals & step_count & payload & final_heap & Hargs & Hsteps).
    set (specs' := GoEffects.with_entry func pre post specs) in *.
    assert (Hspec : specs' (GoEffects.entry func) = GoEffects.Spec pre post) by
      (unfold specs', GoEffects.with_entry; now rewrite String.eqb_refl).
    destruct (E.prepare_function (GoEffects.program func) (GoEffects.entry func) [] vals)
      as [frame | err] eqn:Hprepared.
    + apply (GoEffectsExt.safe_steps (GoEffects.program func) specs' False true 3
        (GoEffects.lift_invs invs) (fun _ _ => True) growth
        (GoEffectsExt.mode_strict 3)
        (GoEffectsExt.program_vc_lift _ _ _ _ _ _ _ Hvc) step_count _ _ Hsteps).
      apply (GoEffectsExt.start_safe func specs' False true 3 invs _ args vals).
      * exact Hvc.
      * exact Hargs.
      * intros _.
        exists frame.
        exact Hprepared.
      * rewrite Hspec.
        exact Hpre.
      * cbn.
        auto.
    + unfold E.start, E.start_with_heap in Hsteps.
      rewrite Hprepared in Hsteps.
      apply SliceOps.invalid_terminal in Hsteps.
      discriminate Hsteps.
  - exact (GoEffectsExt.nostuck_of_vc_x3 func pre post False specs invs Hcheck Hvc).
Qed.

(**
  [safe_vendored_steps0] proves that [GoEffectsExt.safe] at level [0] is preserved along
  every vendored [E.steps] execution, including transitions to [E.Invalid].

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps function names to their specifications.
  Takes [panic_prop] which is the proposition required on panic.
  Takes [invs] which supplies loop invariants.
  Takes [top_post] which is the top-level return postcondition.
  Takes [step_count] which is the number of execution steps.
  Takes [start_cfg] and [end_cfg] which are the initial and resulting configurations.
*)
Local Lemma safe_vendored_steps0
  program specs panic_prop invs top_post step_count start_cfg end_cfg :
  GoEffectsExt.program_vc_h program specs panic_prop true 0 invs (E.functions program) ->
  E.steps program step_count start_cfg end_cfg ->
  GoEffectsExt.safe program specs panic_prop true 0 top_post start_cfg ->
  GoEffectsExt.safe program specs panic_prop true 0 top_post end_cfg.
Proof.
  intros Hvc Hsteps.
  induction Hsteps as [cfg | count first middle last Hstep Hrest IH];
    intros Hsafe; [exact Hsafe |].
  apply IH.
  inversion Hstep as [active callers initial_heap]; subst.
  assert (Hnext_eq :
    match E.active_phase active with
    | E.Executing current => E.execute program active callers initial_heap current
    | E.Unwinding reason  => E.unwind program active callers initial_heap reason
    end = StringOps.next program active callers initial_heap).
  { unfold GoEffectsExt.safe in Hsafe.
    cbv beta iota in Hsafe.
    destruct Hsafe as (_ & _ & _ & Hphase).
    unfold StringOps.next.
    destruct (E.active_phase active) as [current | reason]; [| reflexivity].
    destruct Hphase as (loop_invs & ret_post & Hwp & _).
    destruct current as
      [| | | | | | | | names callee_id arguments | | | | | | | | | |];
      try reflexivity.
    cbn [StringOps.execute].
    cbn [GoEffectsExt.wp] in Hwp.
    destruct (SliceOps.slice_call program callee_id) as [op5 |];
      [exfalso; exact Hwp |].
    destruct (StringOps3.string_call program callee_id) as [op3 |];
      [exfalso; exact Hwp |].
    destruct (StringOps2.string_call program callee_id) as [op2 |];
      [exfalso; exact Hwp |].
    destruct (StringOps.string_call program callee_id) as [op1 |] eqn:Hstr_call;
      [| reflexivity].
    exfalso.
    exact Hwp. }
  rewrite Hnext_eq.
  assert (Hstep1 :
    StringOps.steps program 1
      (E.Running active callers initial_heap)
      (StringOps.next program active callers initial_heap)).
  { econstructor; [constructor | constructor]. }
  exact (GoEffectsExt.safe_steps1 program specs panic_prop true 0 invs top_post
    SliceOps.go_growth (GoEffectsExt.mode_strict 0) Hvc 1 _ _ eq_refl Hstep1 Hsafe).
Qed.

(**
  [fx0_all_of_vc] discharges contracts, panic-freedom, and progress for a pure
  [GoEffects] function in a single [GoEffectsExt.wp] pass at level [0].

  Takes [func] which is the entry Go function under verification.
  Takes [pre] which is the pure entry precondition.
  Takes [post] which is the pure entry postcondition.
  Takes [specs] which maps helper function names to their specifications.
  Takes [invs] which supplies loop invariants for the program.
*)
Lemma fx0_all_of_vc func pre post specs invs :
  GoEffects.check_function func = true ->
  GoEffectsExt.program_vc (GoEffects.program func)
    (GoEffects.with_entry func pre post specs)
    False true 0 invs (E.functions (GoEffects.program func)) ->
  Triple.holds GoEffects.returns func pre post /\
  GoEffects.never_panics func pre /\
  GoEffects.never_stuck func pre.
Proof.
  intros Hcheck Hvc.
  set (specs' := GoEffects.with_entry func pre post specs) in *.
  assert (Hspec : specs' (GoEffects.entry func) = GoEffects.Spec pre post) by
    (unfold specs', GoEffects.with_entry; now rewrite String.eqb_refl).
  split; [| split].
  - intros args result Hpre (vals & step_count & final_state & final_heap & Hargs & Hsteps).
    destruct (E.prepare_function (GoEffects.program func) (GoEffects.entry func) [] vals)
      as [frame | err] eqn:Hprepared.
    + apply (safe_vendored_steps0 (GoEffects.program func) specs' False
        (GoEffects.lift_invs invs) (fun ret_val _ => post args ret_val)
        step_count _ _ (GoEffectsExt.program_vc_lift _ _ _ _ _ _ _ Hvc) Hsteps).
      apply (GoEffectsExt.start_safe func specs' False true 0 invs _ args vals).
      * exact Hvc.
      * exact Hargs.
      * intros _.
        exists frame.
        exact Hprepared.
      * rewrite Hspec.
        exact Hpre.
      * rewrite Hspec.
        cbn.
        auto.
    + unfold E.start, E.start_with_heap in Hsteps.
      rewrite Hprepared in Hsteps.
      apply StringOps.vendored_invalid_terminal in Hsteps.
      discriminate Hsteps.
  - intros args Hpre (vals & step_count & payload & final_heap & Hargs & Hsteps).
    destruct (E.prepare_function (GoEffects.program func) (GoEffects.entry func) [] vals)
      as [frame | err] eqn:Hprepared.
    + apply (safe_vendored_steps0 (GoEffects.program func) specs' False
        (GoEffects.lift_invs invs) (fun _ _ => True)
        step_count _ _ (GoEffectsExt.program_vc_lift _ _ _ _ _ _ _ Hvc) Hsteps).
      apply (GoEffectsExt.start_safe func specs' False true 0 invs _ args vals).
      * exact Hvc.
      * exact Hargs.
      * intros _.
        exists frame.
        exact Hprepared.
      * rewrite Hspec.
        exact Hpre.
      * cbn.
        auto.
    + unfold E.start, E.start_with_heap in Hsteps.
      rewrite Hprepared in Hsteps.
      apply StringOps.vendored_invalid_terminal in Hsteps.
      discriminate Hsteps.
  - intros args vals Hpre Hargs Htyped step_count error_val final_heap Hsteps.
    exact (safe_vendored_steps0 (GoEffects.program func) specs' False
      (GoEffects.lift_invs invs) (fun _ _ => True)
      step_count _ _ (GoEffectsExt.program_vc_lift _ _ _ _ _ _ _ Hvc) Hsteps
      (GoEffectsExt.strict_start func pre post specs False 0 invs
        (fun _ _ => True) args vals Hcheck Hvc Hpre Hargs Htyped (fun _ _ _ => I))).
Qed.

(**
  [rh_wrap_u64_id] simplifies [RSE.wrap_u 64] to the identity for in-range unsigned
  64-bit integers.

  Takes [x] ([Z]) which lies in [0 .. 2^64 - 1].
*)
Lemma rh_wrap_u64_id x : 0 <= x < 18446744073709551616 -> RSE.wrap_u 64 x = x.
Proof.
  intros Hbounds.
  unfold RSE.wrap_u, RSE.modulus.
  apply Z.mod_small.
  exact Hbounds.
Qed.

(**
  [rh_wrap_s64_id] simplifies [RSE.wrap_s 64] to the identity for in-range signed
  64-bit integers.

  Takes [x] ([Z]) which lies in [-2^63 .. 2^63 - 1].
*)
Lemma rh_wrap_s64_id x :
  -9223372036854775808 <= x < 9223372036854775808 ->
  RSE.wrap_s 64 x = x.
Proof.
  intros Hbounds.
  unfold RSE.wrap_s, RSE.half, RSE.modulus.
  change (2 ^ (64 - 1)) with 9223372036854775808.
  change (2 ^ 64) with 18446744073709551616.
  rewrite Z.mod_small by lia.
  lia.
Qed.

(**
  [decode_le16_bounds] bounds the 16-bit little-endian integer decoded from any byte
  list to [0 .. 65535].

  Takes [bytes] ([list Z]) which holds the input bytes.
*)
Lemma decode_le16_bounds bytes :
  0 <= SliceOps.decode_le SliceOps.EW16 bytes < 65536.
Proof.
  unfold SliceOps.decode_le.
  destruct bytes as [| b0 [| b1 [| ? ?]]]; try lia.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b1 256 ltac:(lia)).
  lia.
Qed.

(**
  [decode_le32_bounds] bounds the 32-bit little-endian integer decoded from any byte
  list to [0 .. 2^32 - 1].

  Takes [bytes] ([list Z]) which holds the input bytes.
*)
Lemma decode_le32_bounds bytes :
  0 <= SliceOps.decode_le SliceOps.EW32 bytes < 4294967296.
Proof.
  unfold SliceOps.decode_le.
  destruct bytes as [| b0 [| b1 [| b2 [| b3 [| ? ?]]]]]; try lia.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b1 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b2 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b3 256 ltac:(lia)).
  lia.
Qed.

(**
  [decode_le64_bounds] bounds the 64-bit little-endian integer decoded from any byte
  list to [0 .. 2^64 - 1].

  Takes [bytes] ([list Z]) which holds the input bytes.
*)
Lemma decode_le64_bounds bytes :
  0 <= SliceOps.decode_le SliceOps.EW64 bytes < 18446744073709551616.
Proof.
  unfold SliceOps.decode_le.
  destruct bytes as
    [| b0 [| b1 [| b2 [| b3 [| b4 [| b5 [| b6 [| b7 [| ? ?]]]]]]]]]; try lia.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b1 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b2 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b3 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b4 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b5 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b6 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b7 256 ltac:(lia)).
  lia.
Qed.

(**
  [land_low32_decode64] extracts the low 32-bit little-endian word from a 64-bit
  little-endian decode of eight bytes.

  Takes [b0], [b1], [b2], [b3], [b4], [b5], [b6], and [b7] ([Z]) which are the eight
  input bytes in little-endian order.
*)
Lemma land_low32_decode64 b0 b1 b2 b3 b4 b5 b6 b7 :
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  0 <= b4 < 256 -> 0 <= b5 < 256 -> 0 <= b6 < 256 -> 0 <= b7 < 256 ->
  Z.land (SliceOps.decode_le SliceOps.EW64 [b0; b1; b2; b3; b4; b5; b6; b7]) 4294967295 =
  b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.
Proof.
  intros Hb0 Hb1 Hb2 Hb3 Hb4 Hb5 Hb6 Hb7.
  unfold SliceOps.decode_le.
  rewrite !Z.mod_small by lia.
  change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia.
  replace (2 ^ 32) with 4294967296 by reflexivity.
  symmetry.
  apply (Z.mod_unique _ 4294967296
    (b4 + b5 * 256 + b6 * 65536 + b7 * 16777216)); lia.
Qed.

(**
  [shiftr_high32_decode64] extracts the high 32-bit little-endian word from a 64-bit
  little-endian decode of eight bytes.

  Takes [b0], [b1], [b2], [b3], [b4], [b5], [b6], and [b7] ([Z]) which are the eight
  input bytes in little-endian order.
*)
Lemma shiftr_high32_decode64 b0 b1 b2 b3 b4 b5 b6 b7 :
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  0 <= b4 < 256 -> 0 <= b5 < 256 -> 0 <= b6 < 256 -> 0 <= b7 < 256 ->
  Z.shiftr (SliceOps.decode_le SliceOps.EW64 [b0; b1; b2; b3; b4; b5; b6; b7]) 32 =
  b4 + 256 * b5 + 65536 * b6 + 16777216 * b7.
Proof.
  intros Hb0 Hb1 Hb2 Hb3 Hb4 Hb5 Hb6 Hb7.
  unfold SliceOps.decode_le.
  rewrite !Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 32) with 4294967296 by reflexivity.
  symmetry.
  apply (Z.div_unique _ 4294967296 _
    (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216)); lia.
Qed.

(**
  [shiftr_bound32] bounds [Z.shiftr x 32] to [0 .. 2^32 - 1] for any unsigned 64-bit
  integer [x].

  Takes [x] ([Z]) which lies in [0 .. 2^64 - 1].
*)
Lemma shiftr_bound32 x :
  0 <= x < 18446744073709551616 ->
  0 <= Z.shiftr x 32 < 4294967296.
Proof.
  intros Hbounds.
  rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 32) with 4294967296 by reflexivity.
  split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; lia.
Qed.

(**
  [shiftr_bound16] bounds [Z.shiftr x 16] to [0 .. 65535] for any unsigned 32-bit
  integer [x].

  Takes [x] ([Z]) which lies in [0 .. 2^32 - 1].
*)
Lemma shiftr_bound16 x :
  0 <= x < 4294967296 ->
  0 <= Z.shiftr x 16 < 65536.
Proof.
  intros Hbounds.
  rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 16) with 65536 by reflexivity.
  split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; lia.
Qed.

(**
  [norm_u32_sub1] evaluates unsigned 32-bit subtraction by 1 with wrap-around at zero.

  Takes [x] ([Z]) which lies in [0 .. 2^32 - 1].
*)
Lemma norm_u32_sub1 x :
  0 <= x < 4294967296 ->
  Words.normalize Words.Uint32 (x - 1) = if Z.eqb x 0 then 4294967295 else x - 1.
Proof.
  intros Hbounds.
  destruct (Z.eqb_spec x 0) as [-> | Hnonzero].
  - vm_compute.
    reflexivity.
  - apply Words.normalize_uint32_small.
    unfold Words.uint32_modulus.
    lia.
Qed.

(**
  [seq_of_frozen] computes the logical length and capacity of an inline frozen slice.

  Takes [elems] which holds the active slice elements.
  Takes [extra] which holds the spare capacity elements beyond the slice length.
*)
Lemma seq_of_frozen elems extra :
  RSE.length (GoSlices.seq_of (Some (SliceOps.frozen elems extra))) =
    Z.of_nat (List.length elems) /\
  RSE.capacity (GoSlices.seq_of (Some (SliceOps.frozen elems extra))) =
    Z.of_nat (List.length elems + List.length extra).
Proof.
  unfold GoSlices.seq_of, SliceOps.frozen, RSE.length, RSE.capacity.
  cbn [RSE.elems RSE.cap].
  rewrite SliceOps.view_inline_norm, SliceOps.vcap_inline_norm by reflexivity.
  rewrite length_map.
  split; lia.
Qed.

(**
  [seq_of_nil] shows that a nil slice interface value has length 0 and capacity 0.
*)
Lemma seq_of_nil :
  RSE.length (GoSlices.seq_of (Some (Memory.InterfaceValue None))) = 0 /\
  RSE.capacity (GoSlices.seq_of (Some (Memory.InterfaceValue None))) = 0.
Proof. split; reflexivity. Qed.

(**
  [firstn_segment_eq] collapses [SliceOps.take_bytes] applied to a [SliceOps.segment]
  into a direct [firstn] of [skipn] when [count <= seg_len].

  Takes [count] ([nat]) which is the number of bytes taken.
  Takes [offset] ([nat]) which is the starting byte offset.
  Takes [seg_len] ([nat]) which is the segment length.
  Takes [elems] ([list Z]) which is the backing byte list.
*)
Lemma firstn_segment_eq count offset seg_len (elems : list Z) :
  (count <= seg_len)%nat ->
  SliceOps.take_bytes count (SliceOps.segment offset seg_len elems) =
  firstn count (skipn offset elems).
Proof.
  intros Hbound.
  unfold SliceOps.take_bytes, SliceOps.segment.
  rewrite firstn_firstn.
  f_equal.
  lia.
Qed.

(**
  [firstn_skipn_2] expands a 2-byte slice at [offset] into an explicit 2-element list
  of [nth] lookups.

  Takes [offset] ([nat]) which is the starting byte offset.
  Takes [elems] ([list Z]) which is the backing byte list.
*)
Lemma firstn_skipn_2 offset (elems : list Z) :
  (offset + 2 <= List.length elems)%nat ->
  firstn 2 (skipn offset elems) = [nth offset elems 0; nth (offset + 1) elems 0]%list.
Proof.
  intros Hbounds.
  assert (Hlength : (2 <= List.length (skipn offset elems))%nat)
    by (rewrite length_skipn; lia).
  destruct (skipn offset elems) as [| a0 [| a1 rest]] eqn:Hskip;
    cbn in Hlength; try lia.
  cbn [firstn].
  repeat f_equal; [replace offset with (offset + 0)%nat by lia |];
    rewrite <- nth_skipn, Hskip; reflexivity.
Qed.

(**
  [firstn_skipn_4] expands a 4-byte slice at [offset] into an explicit 4-element list
  of [nth] lookups.

  Takes [offset] ([nat]) which is the starting byte offset.
  Takes [elems] ([list Z]) which is the backing byte list.
*)
Lemma firstn_skipn_4 offset (elems : list Z) :
  (offset + 4 <= List.length elems)%nat ->
  firstn 4 (skipn offset elems) =
  [nth offset elems 0; nth (offset + 1) elems 0;
   nth (offset + 2) elems 0; nth (offset + 3) elems 0]%list.
Proof.
  intros Hbounds.
  assert (Hlength : (4 <= List.length (skipn offset elems))%nat)
    by (rewrite length_skipn; lia).
  destruct (skipn offset elems) as [| a0 [| a1 [| a2 [| a3 rest]]]] eqn:Hskip;
    cbn in Hlength; try lia.
  cbn [firstn].
  repeat f_equal; [replace offset with (offset + 0)%nat by lia | | |];
    rewrite <- nth_skipn, Hskip; reflexivity.
Qed.

(**
  [firstn_skipn_8] expands an 8-byte slice at [offset] into an explicit 8-element list
  of [nth] lookups.

  Takes [offset] ([nat]) which is the starting byte offset.
  Takes [elems] ([list Z]) which is the backing byte list.
*)
Lemma firstn_skipn_8 offset (elems : list Z) :
  (offset + 8 <= List.length elems)%nat ->
  firstn 8 (skipn offset elems) =
  [nth offset elems 0; nth (offset + 1) elems 0;
   nth (offset + 2) elems 0; nth (offset + 3) elems 0;
   nth (offset + 4) elems 0; nth (offset + 5) elems 0;
   nth (offset + 6) elems 0; nth (offset + 7) elems 0]%list.
Proof.
  intros Hbounds.
  assert (Hlength : (8 <= List.length (skipn offset elems))%nat)
    by (rewrite length_skipn; lia).
  destruct (skipn offset elems)
    as [| a0 [| a1 [| a2 [| a3 [| a4 [| a5 [| a6 [| a7 rest]]]]]]]] eqn:Hskip;
    cbn in Hlength; try lia.
  cbn [firstn].
  repeat f_equal; [replace offset with (offset + 0)%nat by lia | | | | | | |];
    rewrite <- nth_skipn, Hskip; reflexivity.
Qed.

(**
  [nth_elems_in_256] extracts the byte range [0 .. 255] for any element of a list
  satisfying [SliceOps.elems_in 0 256].

  Takes [elems] ([list Z]) which holds the byte values.
  Takes [index] ([nat]) which is the lookup index.
*)
Lemma nth_elems_in_256 elems index :
  SliceOps.elems_in 0 256 elems ->
  0 <= nth index elems 0 < 256.
Proof.
  intros Hbytes.
  apply (SliceOps.elems_in_nth 0 256 elems index); [lia | exact Hbytes].
Qed.

(**
  [nth_error_app_last] reads the freshly appended element at index [List.length heap].

  Takes [heap] ([list A]) which is the existing heap prefix.
  Takes [item] ([A]) which is the newly appended element.
*)
Lemma nth_error_app_last {A} (heap : list A) (item : A) :
  nth_error (heap ++ [item])%list (List.length heap) = Some item.
Proof.
  rewrite nth_error_app2, Nat.sub_diag by lia.
  reflexivity.
Qed.

(**
  [put_nth_app_last] replaces the freshly appended element at index [List.length heap].

  Takes [heap] ([list A]) which is the existing heap prefix.
  Takes [old_item] and [new_item] ([A]) which are the previous and replacement elements.
*)
Lemma put_nth_app_last {A} (heap : list A) (old_item new_item : A) :
  Memory.put_nth (List.length heap) new_item (heap ++ [old_item])%list =
  Some (heap ++ [new_item])%list.
Proof.
  induction heap as [| head tail IH].
  - reflexivity.
  - cbn.
    rewrite IH.
    reflexivity.
Qed.
