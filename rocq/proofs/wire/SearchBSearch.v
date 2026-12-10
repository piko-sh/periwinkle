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
From Proofs.proofs.wire Require Import
  SearchHelpers SearchCore SearchStep SearchKeyAtStep.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [solve_twp_no_touch_pre] discharges the callee-precondition obligation of
  [twp_no_touch_ext] when lower-ranked callees use [GoEffects.no_spec].
*)
Ltac solve_twp_no_touch_pre :=
  let callee := fresh "callee" in
  let ca := fresh "ca" in
  let ch := fresh "ch" in
  let Hlt := fresh "Hlt" in
  intros callee ca ch Hlt;
  unfold EntryHeap.with_entry;
  match goal with
  | |- GoEffects.spec_pre (if String.eqb callee ?entry then _ else _) _ _ =>
      let Heq := fresh "Heq" in
      destruct (String.eqb callee entry) eqn:Heq;
      [ apply String.eqb_eq in Heq; rewrite Heq in Hlt; vm_compute in Hlt; discriminate
      | exact I ]
  | _ => exact I
  end.

(**
  [bsearch_term_inv] is the shared loop invariant for proving termination of
  all four string-key binary searches, tracking a non-negative [low] integer
  and a valid [high] value.

  Takes [env] ([E.env]) which is the local environment at the loop header.
  Takes [heap] ([Memory.heap]) which is the heap at the loop header.
*)
Definition bsearch_term_inv (env : E.env) (heap : Memory.heap) : Prop :=
  exists low high,
    H.lookup "low" env = Some (Memory.Leaf (Core.VInt low)) /\
    H.lookup "high" env = Some (Memory.Leaf (Core.VInt high)) /\
    0 <= low /\
    Core.signed64 high.

(**
  [prove_bsearch_term_entry] discharges the termination verification condition
  [tfn_vc] for [LowerBoundStringKeyBytes], [FindStringKeyBytes],
  [LowerBoundStringKey], and [FindStringKey].
*)
Ltac prove_bsearch_term_entry :=
  unfold GoEffectsTotal.tfn_vc, EntryHeap.with_entry;
  cbn [GoEffects.entry E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb GoEffectsTotal.rank_level
       GoEffectsTotal.rank_measure];
  split; [reflexivity |];
  intros args vals env0 Hargs Hprep heap Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  repeat match type of Hargs with
  | context [match H.lookup ?key args with _ => _ end] =>
      let val := fresh "val" in
      let Hlk := fresh "Hlk" in
      destruct (H.lookup key args) as [val |] eqn:Hlk;
      cbn in Hargs;
      [| discriminate]
  end;
  injection Hargs as <-;
  let Hvalues_match := fresh "Hvalues_match" in
  open_prep_fn Hprep Hvalues_match;
  let Hhigh_initial := fresh "Hhigh_initial" in
  match goal with |- GoEffectsTotal.twp _ _ _ _ _ _ _ _ _ _ ?env_init _ =>
    assert (Hhigh_initial : H.lookup "high" env_init = None) by reflexivity end;
  repeat lazymatch goal with
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HAssign "#t0" _) _) _ _ _ _ =>
      fail
  | |- GoEffectsTotal.twp ?prog _ ?rk ?lv _ _ _ (E.HSeq ?stmt1 _) _ _ _ _ =>
      first
      [ apply twp_hseq_step;
        eapply (twp_no_touch_ext prog _ rk lv _ _ _ ["high"; "#t0"]);
        [ vm_compute; reflexivity
        | solve_twp_no_touch_pre
        | intros ? ? Hkeep;
          cbn [GoEffects.on_normal];
          cbv beta;
          rewrite <- (Hkeep "high" (or_introl eq_refl)) in Hhigh_initial;
          clear Hkeep
        | intros; exact I ]
      | lazymatch stmt1 with
        | E.HSeq _ _ => apply twp_hseq_assoc
        end ]
  end;
  let r1 := fresh "r1" in
  let Hassign_zero := fresh "Hassign_zero" in
  let r2 := fresh "r2" in
  let Hassign_low_init := fresh "Hassign_low_init" in
  let vhi := fresh "vhi" in
  let r3 := fresh "r3" in
  let Hassign_high_init := fresh "Hassign_high_init" in
  open_tseq;
  apply twp_hassign_step;
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
  cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
       E.eval_expr StringOps4.H.eval_expr];
  unfold StringOps4.write_register;
  match goal with
  | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env) as [r1 |] eqn:Hassign_zero; [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Htemp_zero_init : H.lookup "#t0" r1 = Some (Memory.Leaf (Core.VInt 0)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_zero); reflexivity);
  assert (Hhigh_after_zero : H.lookup "high" r1 = None)
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_zero); exact Hhigh_initial);
  repeat lazymatch goal with
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HNumeric "#t2" _ _) _) _ _ _ _ =>
      fail
  | |- GoEffectsTotal.twp ?prog _ ?rk ?lv _ _ _ (E.HSeq ?stmt1 _) _ _ _ _ =>
      first
      [ apply twp_hseq_step;
        eapply (twp_no_touch_ext prog _ rk lv _ _ _ ["#t0"; "high"; "#t2"]);
        [ vm_compute; reflexivity
        | solve_twp_no_touch_pre
        | intros ? ? Hkeep;
          cbn [GoEffects.on_normal];
          cbv beta;
          rewrite <- (Hkeep "#t0" (or_introl eq_refl)) in Htemp_zero_init;
          rewrite <- (Hkeep "high" (or_intror (or_introl eq_refl))) in Hhigh_after_zero;
          clear Hkeep
        | intros; exact I ]
      | lazymatch stmt1 with
        | E.HSeq _ _ => apply twp_hseq_assoc
        end ]
  end;
  let rn := fresh "rn" in
  let Hrn := fresh "Hrn" in
  let rt3 := fresh "rt3" in
  let Hassign_right_len := fresh "Hassign_right_len" in
  let z_raw := fresh "z_raw" in
  let hi0 := fresh "hi0" in
  let Hhigh_initial_signed := fresh "Hhigh_initial_signed" in
  open_tseq;
  cbn [GoEffectsTotal.twp E.eval_values E.eval_expr];
  match goal with
  | |- context [H.lookup "#t1" ?env] =>
      destruct (H.lookup "#t1" env) as [vhi |]; [| exact I]
  end;
  unfold Numeric.eval, Numeric.converted;
  destruct (Numeric.integer vhi) as [z_raw |]; [| exact I];
  cbv beta iota;
  set (hi0 := Core.normalize64 z_raw) in *;
  pose proof (Core.normalize64_range z_raw) as Hhigh_initial_signed;
  fold hi0 in Hhigh_initial_signed;
  match goal with
  | |- context [H.assign_local ?nm ?val ?env] =>
      destruct (H.assign_local nm val env) as [rn |] eqn:Hrn; [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Htemp_zero_after_conv : H.lookup "#t0" rn = Some (Memory.Leaf (Core.VInt 0)))
    by (rewrite (assign4_lookup _ _ _ _ _
                   (StringOps4.assign_local_extends _ _ _ _ Hrn));
        exact Htemp_zero_init);
  assert (Htemp_count_after_conv : H.lookup "#t2" rn = Some (Memory.Leaf (Core.VInt hi0)))
    by (rewrite (assign4_lookup _ _ _ _ _
                   (StringOps4.assign_local_extends _ _ _ _ Hrn));
        reflexivity);
  open_tseq;
  apply twp_hassign_step;
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
  cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
       E.eval_expr StringOps4.H.eval_expr];
  rewrite Htemp_count_after_conv;
  cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
  unfold StringOps4.write_register;
  match goal with
  | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env)
        as [rt3 |] eqn:Hassign_right_len;
      [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Htemp_zero_after_copy : H.lookup "#t0" rt3 = Some (Memory.Leaf (Core.VInt 0)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_right_len); exact Htemp_zero_after_conv);
  assert (Htemp_count_after_copy : H.lookup "#t3" rt3 = Some (Memory.Leaf (Core.VInt hi0)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_right_len); reflexivity);
  open_tseq;
  apply twp_hassign_step;
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
  cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
       E.eval_expr StringOps4.H.eval_expr];
  rewrite Htemp_zero_after_copy;
  cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
  unfold StringOps4.write_register;
  match goal with
  | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env) as [r2 |] eqn:Hassign_low_init; [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Hlow_after_init : H.lookup "low" r2 = Some (Memory.Leaf (Core.VInt 0)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_low_init); reflexivity);
  assert (Htemp_count_after_low : H.lookup "#t3" r2 = Some (Memory.Leaf (Core.VInt hi0)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_low_init); exact Htemp_count_after_copy);
  open_tseq;
  apply twp_hassign_step;
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
  cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
       E.eval_expr StringOps4.H.eval_expr];
  rewrite Htemp_count_after_low;
  cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
  unfold StringOps4.write_register;
  match goal with
  | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env)
        as [r3 |] eqn:Hassign_high_init;
      [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Hlow_entry_bound : H.lookup "low" r3 = Some (Memory.Leaf (Core.VInt 0)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_high_init); exact Hlow_after_init);
  assert (Hhigh_entry_bound : H.lookup "high" r3 = Some (Memory.Leaf (Core.VInt hi0)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_high_init); reflexivity);
  repeat lazymatch goal with
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HFor _ _ _) _) _ _ _ _ =>
      fail
  | |- GoEffectsTotal.twp ?prog _ ?rk ?lv _ _ _ (E.HSeq ?stmt1 _) _ _ _ _ =>
      first
      [ apply twp_hseq_step;
        eapply (twp_no_touch_ext prog _ rk lv _ _ _ ["low"; "high"]);
        [ vm_compute; reflexivity
        | solve_twp_no_touch_pre
        | intros ? ? Hkeep;
          cbn [GoEffects.on_normal];
          cbv beta;
          rewrite <- (Hkeep "low" (or_introl eq_refl)) in Hlow_entry_bound;
          rewrite <- (Hkeep "high" (or_intror (or_introl eq_refl))) in Hhigh_entry_bound;
          clear Hkeep
        | intros; exact I ]
      | lazymatch stmt1 with
        | E.HSeq _ _ => apply twp_hseq_assoc
        end ]
  end;
  apply twp_hseq_step;
  apply twp_hfor_step;
  cbn [GoEffects.inv_lookup GoEffectsTotal.meas_lookup];
  repeat match goal with
  | |- context [if ?cond then _ else _] =>
      replace cond with true by (vm_compute; reflexivity)
  end;
  split;
  [ exists 0, hi0;
    repeat split; try assumption;
    unfold Core.signed64 in *; lia
  |];
  intros env1 h2 (lo & high & Hlow & Hhigh & Hlow_nonneg & Hhi_s) _;
  cbn [E.eval_expr];
  rewrite Hlow, Hhigh;
  cbn [Core.eval_bin option_map];
  destruct (Z.ltb_spec lo high) as [Hlth | Hgeh];
  [| cbn [GoEffects.on_normal];
     cbv beta;
     apply twp_hreturn_step;
     destruct (E.eval_values _ _ _);
     exact I ];
  split;
  [ unfold GoSlices.local_int, GoEffects.local_int, GoEffects.int;
    rewrite Hlow, Hhigh;
    cbn [GoEffects.int_of Words.value_integer];
    lia |];
  pose proof (quot_2_mid lo high ltac:(lia)) as (Hmid_r & Hdecrease_lower & Hdecrease_upper);
  let q := fresh "q" in
  let mid := fresh "mid" in
  set (q := Z.quot (high - lo) 2) in *;
  set (mid := lo + q) in *;
  let r4 := fresh "r4" in
  let Hassign_half_span := fresh "Hassign_half_span" in
  let r5 := fresh "r5" in
  let Hassign_middle := fresh "Hassign_middle" in
  open_tseq;
  cbn [GoEffectsTotal.twp E.eval_values E.eval_expr];
  eval_call_dispatch;
  rewrite Hlow, Hhigh;
  cbn [Core.eval_bin option_map];
  rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half in *; lia);
  unfold GoEffectsExt.swp3;
  cbn [StringOps3.eval Z.eqb];
  unfold StringOps3.vint;
  cbn [GoEffectsExt.w_results GoEffectsTotal.top_level Nat.leb
       StringOps4.assign_results];
  fold q;
  rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half in *; lia);
  match goal with
  | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env)
        as [r4 |] eqn:Hassign_half_span;
      [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Hlow_after_half : H.lookup "low" r4 = Some (Memory.Leaf (Core.VInt lo)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_half_span); exact Hlow);
  assert (Hhigh_after_half : H.lookup "high" r4 = Some (Memory.Leaf (Core.VInt high)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_half_span); exact Hhigh);
  assert (Htemp_half_span : H.lookup "#t4" r4 = Some (Memory.Leaf (Core.VInt q)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_half_span); reflexivity);
  open_tseq;
  apply twp_hassign_step;
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
  cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
       E.eval_expr StringOps4.H.eval_expr];
  rewrite Hlow_after_half, Htemp_half_span;
  cbn [Core.eval_bin option_map];
  rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half in *; lia);
  cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
  unfold StringOps4.write_register;
  match goal with
  | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env) as [r5 |] eqn:Hassign_middle; [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Hlow_after_mid : H.lookup "low" r5 = Some (Memory.Leaf (Core.VInt lo)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_middle); exact Hlow_after_half);
  assert (Hhigh_after_mid : H.lookup "high" r5 = Some (Memory.Leaf (Core.VInt high)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_middle); exact Hhigh_after_half);
  assert (Hmiddle_after_mid : H.lookup "middle" r5 = Some (Memory.Leaf (Core.VInt mid)))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_middle); reflexivity);
  repeat lazymatch goal with
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _
         (E.HIf (E.EBinary Core.BLt _ _) _ _) _ _ _ _ =>
      fail
  | |- GoEffectsTotal.twp ?prog _ ?rk ?lv _ _ _ (E.HSeq ?stmt1 _) _ _ _ _ =>
      first
      [ apply twp_hseq_step;
        eapply (twp_no_touch_ext prog _ rk lv _ _ _ ["low"; "high"; "middle"]);
        [ vm_compute; reflexivity
        | solve_twp_no_touch_pre
        | intros ? ? Hkeep;
          cbn [GoEffects.on_normal];
          cbv beta;
          rewrite <- (Hkeep "low" (or_introl eq_refl)) in Hlow_after_mid;
          rewrite <- (Hkeep "high" (or_intror (or_introl eq_refl))) in Hhigh_after_mid;
          rewrite <- (Hkeep "middle"
                        (or_intror (or_intror (or_introl eq_refl)))) in Hmiddle_after_mid;
          clear Hkeep
        | intros; cbn [GoEffects.on_normal]; cbv beta;
          first [ exact I | apply twp_hreturn_step; destruct (E.eval_values _ _ _); exact I ] ]
      | lazymatch stmt1 with
        | E.HSeq _ _ => apply twp_hseq_assoc
        end ]
  end;
  apply twp_if_both;
  [ let r6 := fresh "r6" in
    let Hassign_bound := fresh "Hassign_bound" in
    apply twp_hassign_step;
    unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
    cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
         E.eval_expr StringOps4.H.eval_expr];
    rewrite Hmiddle_after_mid;
    cbn [Core.eval_bin option_map];
    rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half in *; lia);
    cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
    unfold StringOps4.write_register;
    match goal with
    | |- context [StringOps4.assign_local ?nm ?val ?env] =>
        destruct (StringOps4.assign_local nm val env) as [r6 |] eqn:Hassign_bound; [| exact I]
    end;
    cbv beta iota;
    cbn [GoEffects.on_normal];
    cbv beta;
    apply twp_hskip_step;
    cbn [GoEffects.on_normal];
    assert (Hlow_next_iter : H.lookup "low" r6 = Some (Memory.Leaf (Core.VInt (mid + 1))))
      by (rewrite (assign4_lookup _ _ _ _ _ Hassign_bound); reflexivity);
    assert (Hhigh_next_iter : H.lookup "high" r6 = Some (Memory.Leaf (Core.VInt high)))
      by (rewrite (assign4_lookup _ _ _ _ _ Hassign_bound); exact Hhigh_after_mid);
    split;
    [ exists (mid + 1), high;
      repeat split; try assumption; unfold Core.signed64 in *; lia
    | unfold GoSlices.local_int, GoEffects.local_int, GoEffects.int;
      rewrite Hlow, Hhigh, Hlow_next_iter, Hhigh_next_iter;
      cbn [GoEffects.int_of Words.value_integer];
      lia ]
  | let r6 := fresh "r6" in
    let Hassign_bound := fresh "Hassign_bound" in
    apply twp_hassign_step;
    unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
    cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
         E.eval_expr StringOps4.H.eval_expr];
    rewrite Hmiddle_after_mid;
    cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
    unfold StringOps4.write_register;
    match goal with
    | |- context [StringOps4.assign_local ?nm ?val ?env] =>
        destruct (StringOps4.assign_local nm val env) as [r6 |] eqn:Hassign_bound; [| exact I]
    end;
    cbv beta iota;
    cbn [GoEffects.on_normal];
    cbv beta;
    apply twp_hskip_step;
    cbn [GoEffects.on_normal];
    assert (Hlow_next_iter : H.lookup "low" r6 = Some (Memory.Leaf (Core.VInt lo)))
      by (rewrite (assign4_lookup _ _ _ _ _ Hassign_bound); exact Hlow_after_mid);
    assert (Hhigh_next_iter : H.lookup "high" r6 = Some (Memory.Leaf (Core.VInt mid)))
      by (rewrite (assign4_lookup _ _ _ _ _ Hassign_bound); reflexivity);
    split;
    [ exists lo, mid;
      repeat split; try assumption; unfold Core.signed64, Core.int64_half in *; lia
    | unfold GoSlices.local_int, GoEffects.local_int, GoEffects.int;
      rewrite Hlow, Hhigh, Hlow_next_iter, Hhigh_next_iter;
      cbn [GoEffects.int_of Words.value_integer];
      lia ] ].

(**
  [cmp_types] lists the integer local registers tracked by the loop invariant
  of [CompareBytesString].
*)
Definition cmp_types : list (string * Memory.mem_type) :=
  [("index", Memory.Scalar Core.TInt);
   ("#t6", Memory.Scalar Core.TInt);
   ("#t7", Memory.Scalar Core.TInt);
   ("#t8", Memory.Scalar Core.TInt);
   ("#t9", Memory.Scalar Core.TInt);
   ("#t10", Memory.Scalar Core.TInt)].

(**
  [cmp_types_nodup] proves that all register names in [cmp_types] are distinct.
*)
Lemma cmp_types_nodup : NoDup (map fst cmp_types).
Proof.
  repeat constructor; cbn; intuition discriminate.
Qed.

(**
  [cmp_inv] is the partial-correctness loop invariant for the safe-build
  implementation of [CompareBytesString].

  Takes [init_env] ([E.env]) which is the function entry environment.
  Takes [init_heap] ([Memory.heap]) which is the heap before the loop.
  Takes [env] ([E.env]) which is the current local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Definition cmp_inv
    (init_env : E.env) (init_heap : Memory.heap)
    (env : E.env) (heap : Memory.heap) : Prop :=
  exists left_val right_str idx limit,
    H.lookup "left" env = Some left_val /\
    H.lookup "right" env = Some (Memory.StringValue right_str) /\
    H.lookup "#t5" env = Some (Memory.Leaf (Core.VInt limit)) /\
    H.lookup "#t6" env = Some (Memory.Leaf (Core.VInt idx)) /\
    H.lookup "#t11" env = None /\
    H.lookup "#t12" env = None /\
    H.lookup "#t13" env = None /\
    H.lookup "#t14" env = None /\
    owned_or_nil heap left_val /\
    Memory.string_valid right_str = true /\
    0 <= idx <= limit /\
    limit <= Z.of_nat (SliceOps.len (SliceOps.hdr_raw left_val)) /\
    limit <= StringOps.length right_str /\
    reg_typed_map cmp_types env /\
    (forall block,
       SliceOps.contents heap block = SliceOps.contents init_heap block) /\
    (forall slot obj,
       nth_error init_heap slot = Some obj ->
       nth_error heap slot = Some obj).

(**
  [cmp_term_inv] is the termination loop invariant for [CompareBytesString],
  tracking the loop counter [#t6] and bounded upper limit [#t5].

  Takes [env] ([E.env]) which is the local environment at the loop header.
  Takes [heap] ([Memory.heap]) which is the heap at the loop header.
*)
Definition cmp_term_inv (env : E.env) (heap : Memory.heap) : Prop :=
  exists idx limit,
    H.lookup "#t6" env = Some (Memory.Leaf (Core.VInt idx)) /\
    H.lookup "#t5" env = Some (Memory.Leaf (Core.VInt limit)) /\
    0 <= idx /\
    limit < Core.int64_half.

(**
  [string_valid_length] bounds [StringOps.length] of a valid string below
  [Core.int64_half].

  Takes [str] ([string]) which is the validated string value.
*)
Lemma string_valid_length str :
  Memory.string_valid str = true ->
  0 <= StringOps.length str < Core.int64_half.
Proof.
  unfold Memory.string_valid, StringOps.length.
  intros Hvalid.
  apply Z.ltb_lt in Hvalid.
  lia.
Qed.

(**
  [typed_string_inv] unpacks a [Memory.typed Memory.ByteString] witness into
  the underlying string value and its validity proof.

  Takes [val] ([Memory.mem_value]) which is the byte-string memory value.
*)
Lemma typed_string_inv val :
  Memory.typed Memory.ByteString val = true ->
  exists str, val = Memory.StringValue str /\ Memory.string_valid str = true.
Proof.
  destruct val; try discriminate.
  intros Hvalid.
  exists bytes.
  exact (conj eq_refl Hvalid).
Qed.

(**
  [twp_hif_lt_reg] discharges an [E.HIf] comparing two register values with
  [Core.BLt] inside [GoEffectsTotal.twp], hiding the case split on the
  second register behind an opaque lemma.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which supplies call ranks.
  Takes [lv] ([nat]) which is the caller's rank level.
  Takes [cur] ([Z]) which is the caller's rank measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [reg1] ([string]) which is the left integer register name.
  Takes [reg2] ([string]) which is the right register name.
  Takes [then_s] ([E.stmt]) which is the true branch.
  Takes [else_s] ([E.stmt]) which is the false branch.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([GoEffects.result -> Memory.heap -> Prop]) which is the
  return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [z1] ([Z]) which is the integer stored in [reg1].
  Takes [v2] ([Memory.mem_value]) which is the value stored in [reg2].
*)
Lemma twp_hif_lt_reg prog specs ranks lv cur invs meas reg1 reg2 then_s else_s
    post ret_post env heap z1 v2 :
  H.lookup reg1 env = Some (Memory.Leaf (Core.VInt z1)) ->
  H.lookup reg2 env = Some v2 ->
  (forall z2,
     v2 = Memory.Leaf (Core.VInt z2) ->
     if Z.ltb z1 z2
     then GoEffectsTotal.twp prog specs ranks lv cur invs meas
            then_s post ret_post env heap
     else GoEffectsTotal.twp prog specs ranks lv cur invs meas
            else_s post ret_post env heap) ->
  GoEffectsTotal.twp prog specs ranks lv cur invs meas
    (E.HIf (E.EBinary Core.BLt (E.ERegister reg1) (E.ERegister reg2)) then_s else_s)
    post ret_post env heap.
Proof.
  intros Hassign_zero Hassign_low_init Hbody.
  cbn [GoEffectsTotal.twp E.eval_expr].
  rewrite Hassign_zero, Hassign_low_init.
  destruct v2; try exact I.
  destruct v; try exact I.
  cbn [Core.eval_bin option_map].
  specialize (Hbody z eq_refl).
  destruct (Z.ltb z1 z); exact Hbody.
Qed.

(**
  [prove_compare_tvc] discharges the termination verification condition
  [tfn_vc] for [CompareBytesString].
*)
Ltac prove_compare_tvc :=
  unfold GoEffectsTotal.tfn_vc;
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb GoEffectsTotal.rank_level
       GoEffectsTotal.rank_measure];
  split; [reflexivity |];
  intros args vals env0 Hargs Hprep heap Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  repeat match type of Hargs with
  | context [match H.lookup ?key args with _ => _ end] =>
      let val := fresh "val" in
      let Hlk := fresh "Hlk" in
      destruct (H.lookup key args) as [val |] eqn:Hlk;
      cbn in Hargs;
      [| discriminate]
  end;
  injection Hargs as <-;
  let Hvalues_match := fresh "Hvalues_match" in
  open_prep_fn Hprep Hvalues_match;
  apply andb_prop in Hvalues_match as [_ Hvalues_match];
  apply andb_prop in Hvalues_match as [Hstr_t _];
  let str := fresh "str" in
  let Hstr_v := fresh "Hstr_v" in
  let Hstr_len := fresh "Hstr_len" in
  match type of Hstr_t with
  | Memory.typed Memory.ByteString ?vr = true =>
      destruct (typed_string_inv vr Hstr_t) as [str [-> Hstr_v]];
      pose proof (string_valid_length str Hstr_v) as Hstr_len
  end;
  let Hright_entry_lookup := fresh "Hright_entry_lookup" in
  match goal with
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ _ _ _ ?env_init _ =>
      assert (Hright_entry_lookup : H.lookup "right" env_init = Some (Memory.StringValue str))
        by reflexivity
  end;
  repeat lazymatch goal with
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HCall ["#t2"] "#string.len" _) _) _ _ _ _ =>
      fail
  | |- GoEffectsTotal.twp ?prog _ ?rk ?lv _ _ _ (E.HSeq ?stmt1 _) _ _ _ _ =>
      first
      [ apply twp_hseq_step;
        eapply (twp_no_touch_ext prog _ rk lv _ _ _ ["right"; "#t2"]);
        [ vm_compute; reflexivity
        | solve_twp_no_touch_pre
        | intros ? ? Hkeep;
          cbn [GoEffects.on_normal];
          cbv beta;
          rewrite <- (Hkeep "right" (or_introl eq_refl)) in Hright_entry_lookup;
          clear Hkeep
        | intros; exact I ]
      | lazymatch stmt1 with
        | E.HSeq _ _ => apply twp_hseq_assoc
        end ]
  end;
  let rt2 := fresh "rt2" in
  let Hassign_left_len := fresh "Hassign_left_len" in
  open_tseq;
  cbn [GoEffectsTotal.twp E.eval_values E.eval_expr];
  eval_call_dispatch;
  rewrite Hright_entry_lookup;
  cbn [option_map];
  cbv iota;
  unfold GoEffectsExt.swp, GoEffectsExt.w_local, GoEffectsTotal.top_level;
  cbn [StringOps.eval Nat.leb];
  match goal with
  | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env)
        as [rt2 |] eqn:Hassign_left_len;
      [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Hleft_len_after_len :
            H.lookup "#t2" rt2 = Some (Memory.Leaf (Core.VInt (StringOps.length str))))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_left_len); reflexivity);
  let rt3 := fresh "rt3" in
  let Hassign_right_len := fresh "Hassign_right_len" in
  open_tseq;
  apply twp_hassign_step;
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
  cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
       E.eval_expr StringOps4.H.eval_expr];
  rewrite Hleft_len_after_len;
  cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
  unfold StringOps4.write_register;
  match goal with
  | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env)
        as [rt3 |] eqn:Hassign_right_len;
      [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Hright_len_after_len :
            H.lookup "#t3" rt3 = Some (Memory.Leaf (Core.VInt (StringOps.length str))))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_right_len); reflexivity);
  let vt4 := fresh "vt4" in
  let rt4 := fresh "rt4" in
  let Hassign_limit_copy := fresh "Hassign_limit_copy" in
  open_tseq;
  apply twp_hassign_step;
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
  cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
       E.eval_expr StringOps4.H.eval_expr];
  match goal with
  | |- context [H.lookup "#t1" ?env] =>
      destruct (H.lookup "#t1" env) as [vt4 |]; [| exact I]
  end;
  cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
  unfold StringOps4.write_register;
  match goal with
  | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env)
        as [rt4 |] eqn:Hassign_limit_copy;
      [| exact I]
  end;
  cbv beta iota;
  cbn [GoEffects.on_normal];
  close_tseq;
  assert (Hright_len_after_copy :
            H.lookup "#t3" rt4 = Some (Memory.Leaf (Core.VInt (StringOps.length str))))
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_limit_copy); exact Hright_len_after_len);
  assert (Hlimit_after_copy : H.lookup "#t4" rt4 = Some vt4)
    by (rewrite (assign4_lookup _ _ _ _ _ Hassign_limit_copy); reflexivity);
  let z4 := fresh "z4" in
  let r_if := fresh "r_if" in
  let Hr_if := fresh "Hr_if" in
  let Hlimit_after_branch := fresh "Hlimit_after_branch" in
  let Hlim_bd := fresh "Hlim_bd" in
  open_tseq;
  eapply (twp_hif_lt_reg _ _ _ _ _ _ _ "#t3" "#t4" _ _ _ _ rt4 _
            (StringOps.length str) vt4 Hright_len_after_copy Hlimit_after_copy);
  intros z4 ->;
  destruct (Z.ltb_spec (StringOps.length str) z4) as [Hlt_z | Hge_z];
  [ apply twp_hassign_step;
    unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
    cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
         E.eval_expr StringOps4.H.eval_expr];
    rewrite Hright_len_after_copy;
    cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
    unfold StringOps4.write_register;
    match goal with
    | |- context [StringOps4.assign_local ?nm ?val ?env] =>
        destruct (StringOps4.assign_local nm val env) as [r_if |] eqn:Hr_if; [| exact I]
    end;
    cbv beta iota;
    cbn [GoEffects.on_normal];
    assert (Hlimit_after_branch :
              H.lookup "#t4" r_if = Some (Memory.Leaf (Core.VInt (StringOps.length str))))
      by (rewrite (assign4_lookup _ _ _ _ _ Hr_if); reflexivity);
    assert (Hlim_bd : StringOps.length str < Core.int64_half) by lia
  | apply twp_hskip_step;
    cbn [GoEffects.on_normal];
    assert (Hlimit_after_branch :
              H.lookup "#t4" rt4 = Some (Memory.Leaf (Core.VInt z4)))
      by exact Hlimit_after_copy;
    assert (Hlim_bd : z4 < Core.int64_half) by lia ];
  close_tseq;
  (let r1 := fresh "r1" in
   let Hassign_zero := fresh "Hassign_zero" in
   let r2 := fresh "r2" in
   let Hassign_low_init := fresh "Hassign_low_init" in
   open_tseq;
   apply twp_hassign_step;
   unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
   cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
        E.eval_expr StringOps4.H.eval_expr];
   rewrite Hlimit_after_branch;
   cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
   unfold StringOps4.write_register;
   match goal with
   | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env) as [r1 |] eqn:Hassign_zero; [| exact I]
   end;
   cbv beta iota;
   cbn [GoEffects.on_normal];
   close_tseq;
   let Hlimit_after_init := fresh "Hlimit_after_init" in
   match type of Hlimit_after_branch with
   | H.lookup "#t4" _ = Some (Memory.Leaf (Core.VInt ?l0)) =>
       assert (Hlimit_after_init : H.lookup "#t5" r1 = Some (Memory.Leaf (Core.VInt l0)))
         by (rewrite (assign4_lookup _ _ _ _ _ Hassign_zero); reflexivity)
   end;
   repeat lazymatch goal with
   | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HFor _ _ _) _) _ _ _ _ =>
       fail
   | |- GoEffectsTotal.twp _ _ _ _ _ _ _
          (E.HSeq (E.HAssign "#t6" (E.EValue (Memory.Leaf (Core.VInt 0))))
             (E.HSeq (E.HFor _ _ _) _)) _ _ _ _ =>
       fail
   | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
       apply twp_hseq_assoc
   | |- GoEffectsTotal.twp ?prog _ ?rk ?lv _ _ _ (E.HSeq _ _) _ _ _ _ =>
       apply twp_hseq_step;
       eapply (twp_no_touch_ext prog _ rk lv _ _ _ ["#t5"]);
       [ vm_compute; reflexivity
       | solve_twp_no_touch_pre
       | intros ? ? Hkeep;
         cbn [GoEffects.on_normal];
         cbv beta;
         rewrite <- (Hkeep "#t5" (or_introl eq_refl)) in Hlimit_after_init;
         clear Hkeep
       | intros; exact I ]
   end;
   open_tseq;
   apply twp_hassign_step;
   unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
   cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
        E.eval_expr StringOps4.H.eval_expr];
   unfold StringOps4.write_register;
   match goal with
   | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env) as [r2 |] eqn:Hassign_low_init; [| exact I]
   end;
   cbv beta iota;
   cbn [GoEffects.on_normal];
   close_tseq;
   assert (Hindex_loop_header : H.lookup "#t6" r2 = Some (Memory.Leaf (Core.VInt 0)))
     by (rewrite (assign4_lookup _ _ _ _ _ Hassign_low_init); reflexivity);
   match type of Hlimit_after_init with
   | H.lookup "#t5" _ = Some ?v5 =>
       assert (Hlimit_loop_header : H.lookup "#t5" r2 = Some v5)
         by (rewrite (assign4_lookup _ _ _ _ _ Hassign_low_init); exact Hlimit_after_init)
   end;
   apply twp_hseq_step;
   apply twp_hfor_step;
   cbn [GoEffects.inv_lookup GoEffectsTotal.meas_lookup];
   repeat match goal with
   | |- context [GoEffects.stmt_eqb ?s1 ?s2] =>
       replace (GoEffects.stmt_eqb s1 s2) with true by (vm_compute; reflexivity)
   end;
   split;
   [ eexists 0, _;
     repeat split; try eassumption; lia
   |];
   intros env1 h2
     (idx & limit & Hindex_register & Hlimit_register & Hindex_entry_zero & Hlim) _;
   cbn [E.eval_expr];
   rewrite Hindex_register, Hlimit_register;
   cbn [Core.eval_bin option_map];
   destruct (Z.ltb_spec idx limit) as [Hlt | Hge];
   [| cbn [GoEffects.on_normal];
      cbv beta;
      lazymatch goal with
      | |- GoEffectsTotal.twp ?prog _ _ _ _ _ _ _ _ _ _ _ =>
          eapply (twp_no_touch_ext prog _ _ _ _ _ _ []);
          [ vm_compute; reflexivity
          | solve_twp_no_touch_pre
          | intros; exact I
          | intros; exact I ]
      end ];
   split;
   [ unfold GoSlices.local_int, GoEffects.local_int, GoEffects.int;
     rewrite Hindex_register, Hlimit_register;
     cbn [GoEffects.int_of Words.value_integer];
     lia |];
   lazymatch goal with
   | |- GoEffectsTotal.twp ?prog _ _ _ _ _ _ _ _ _ _ _ =>
       eapply (twp_no_touch_ext prog _ _ _ _ _ _ ["#t5"; "#t6"])
   end;
   [ vm_compute; reflexivity
   | solve_twp_no_touch_pre
   |
   | intros;
     cbn [GoEffects.on_break];
     eapply (twp_no_touch_ext _ _ _ _ _ _ _ []);
     [ vm_compute; reflexivity
     | solve_twp_no_touch_pre
     | intros; exact I
     | intros; exact I ] ];
   intros r3 h3 Hkeep;
   cbn [GoEffects.on_normal];
   cbv beta;
   let Hlimit_before_step := fresh "Hlimit_before_step" in
   let Hindex_before_step := fresh "Hindex_before_step" in
   pose proof Hlimit_register as Hlimit_before_step;
   pose proof Hindex_register as Hindex_before_step;
   rewrite <- (Hkeep "#t5" (or_introl eq_refl)) in Hlimit_before_step;
   rewrite <- (Hkeep "#t6" (or_intror (or_introl eq_refl))) in Hindex_before_step;
   let r4 := fresh "r4" in
   let Hassign_half_span := fresh "Hassign_half_span" in
   apply twp_hassign_step;
   unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
   cbn [GoEffectsTotal.top_level Nat.leb StringOps4.heap_execute
        E.eval_expr StringOps4.H.eval_expr];
   rewrite Hindex_before_step;
   cbn [Core.eval_bin option_map];
   rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half in *; lia);
   cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
   unfold StringOps4.write_register;
   match goal with
   | |- context [StringOps4.assign_local ?nm ?val ?env] =>
      destruct (StringOps4.assign_local nm val env)
        as [r4 |] eqn:Hassign_half_span;
      [| exact I]
   end;
   cbv beta iota;
   cbn [GoEffects.on_normal];
   assert (Hindex_after_step : H.lookup "#t6" r4 = Some (Memory.Leaf (Core.VInt (idx + 1))))
     by (rewrite (assign4_lookup _ _ _ _ _ Hassign_half_span); reflexivity);
   assert (Hlimit_after_step : H.lookup "#t5" r4 = Some (Memory.Leaf (Core.VInt limit)))
     by (rewrite (assign4_lookup _ _ _ _ _ Hassign_half_span); exact Hlimit_before_step);
   split;
   [ exists (idx + 1), limit;
     repeat split; try assumption; lia
   | unfold GoSlices.local_int, GoEffects.local_int, GoEffects.int;
     rewrite Hindex_register, Hlimit_register, Hindex_after_step, Hlimit_after_step;
     cbn [GoEffects.int_of Words.value_integer];
     lia ]).

(**
  [arg_hview] reads the byte-slice view of a named argument from an entry
  environment and heap, defaulting to the empty list when absent.

  Takes [heap] ([Memory.heap]) which holds the backing slice blocks.
  Takes [args] ([GoEffects.args]) which maps parameter names to values.
  Takes [name] ([string]) which is the byte-slice parameter name.
*)
Definition arg_hview
    (heap : Memory.heap) (args : GoEffects.args) (name : string) : list Z :=
  match H.lookup name args with
  | Some val => SliceOps.hview heap val
  | None     => []
  end.

(**
  [arg_key_at] builds the pure key-lookup function [Z -> list Z] for an entry
  [StringKeyIndex] parameter flattened into [args] and backed by [heap].

  Takes [heap] ([Memory.heap]) which holds the backing slice blocks.
  Takes [args] ([GoEffects.args]) which holds the flattened index parameters.
*)
Definition arg_key_at (heap : Memory.heap) (args : GoEffects.args) : Z -> list Z :=
  string_key_at_model
    (arg_hview heap args "index.Buffer")
    (arg_hview heap args "index.StringOffsets")
    (arg_hview heap args "index.StringData")
    (GoEffects.int args "index.Section.Offset")
    (GoEffects.int args "index.Section.Stride")
    (GoEffects.int args "index.RefVector.Offset")
    (GoEffects.int args "index.Start")
    (GoEffects.int args "index.Count")
    (GoEffects.int args "index.KeyOffset")
    (GoEffects.int args "index.StringCount")
    (GoEffects.bool args "index.RefVector.Present")
    (GoEffects.bool args "index.Offsets16").

(**
  [zero_search_args] provides a concrete zero-valued argument map matching the
  flattened parameter list of byte-key binary-search entry functions.
*)
Definition zero_search_args : GoEffects.args :=
  [("index.Buffer", Memory.InterfaceValue None);
   ("index.StringOffsets", Memory.InterfaceValue None);
   ("index.StringData", Memory.InterfaceValue None);
   ("index.Section.Offset", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.Section.ByteLength", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.Section.Count", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.Section.Stride", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.Section.Present", Memory.Leaf (Core.VBool false));
   ("index.Section.Flags", Memory.Leaf (Core.VInt 0));
   ("index.RefVector.Offset", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.RefVector.ByteLength", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.RefVector.Count", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.RefVector.Stride", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.RefVector.Present", Memory.Leaf (Core.VBool false));
   ("index.RefVector.Flags", Memory.Leaf (Core.VInt 0));
   ("index.Start", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.Count", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.KeyOffset", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.StringCount", Memory.WordValue (Words.Word Words.Uint32 0));
   ("index.Offsets16", Memory.Leaf (Core.VBool false));
   ("key", Memory.InterfaceValue None)].

(**
  [wp_hload_reg_step] executes one [E.HLoad] inside a binary-search loop while
  discharging place resolution, heap load, and register typing in dedicated
  side goals without touching the remaining continuation.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which enables strict typing checks.
  Takes [lv] ([nat]) which is the semantics extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [types] ([list (string * Memory.mem_type)]) which lists tracked locals.
  Takes [name] ([string]) which is the destination register name.
  Takes [mem_ty] ([Memory.mem_type]) which is the register's declared type.
  Takes [loc] ([E.place]) which is the source heap place.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [addr] ([Memory.address]) which is the resolved heap address.
  Takes [val] ([Memory.mem_value]) which is the loaded value.
*)
Lemma wp_hload_reg_step prog specs panic_post strict lv invs types name mem_ty loc
    post ret_post env heap addr val :
  Nat.leb 4 lv = true ->
  NoDup (map fst types) ->
  reg_typed_map types env ->
  In (name, mem_ty) types ->
  (match mem_ty with
   | Memory.Scalar Core.TInt
   | Memory.Scalar Core.TBool
   | Memory.Interface
   | Memory.Word _
   | Memory.Pointer _ => True
   | _ => mem_ty = ski_type
   end) ->
  H.resolve_place (E.heap_program prog) heap env (E.lower_place prog env loc) =
  H.Address addr ->
  Memory.load heap addr = Memory.Ok val ->
  Memory.typed mem_ty val = true ->
  (reg_typed_map types (H.update name val env) ->
   GoEffects.on_normal post (H.update name val env) heap) ->
  GoEffectsExt.wp prog specs panic_post strict lv invs
    (E.HLoad name loc) post ret_post env heap.
Proof.
  intros Hlv Hnd Hregister_types Hin Hkind Hres Hload Hval Hpost.
  destruct (assign_reg_typed_ok types env name mem_ty val Hnd Hregister_types Hin Hkind Hval)
    as [_ [Ha Ht]].
  exact (wp_hload_step prog specs panic_post strict lv invs name loc post ret_post
           env heap addr val (H.update name val env) Hlv Hres Hload Ha (Hpost Ht)).
Qed.

(**
  [step_bsearch_reg] symbolically executes one register assignment or struct
  field load inside a binary-search loop while refreshing [reg_typed_map].

  Takes [types] ([list (string * Memory.mem_type)]) which lists tracked locals.
  Takes [types_nodup] ([NoDup (map fst types)]) which witnesses unique names.
  Takes [Hregister_types] ([ident]) which names the [reg_typed_map] hypothesis.
*)
Ltac step_bsearch_reg types types_nodup Hregister_types :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      simple apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HAssign ?x _) _) _ _ _ _ =>
      in_seq ltac:(
        apply wp_hassign_step;
        unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
        cbn [StringOps4.heap_execute E.eval_expr StringOps4.H.eval_expr
             Core.eval_bin option_map Nat.leb];
        norm_w;
        repeat match goal with
        | H : H.lookup ?y _ = Some _ |- context [H.lookup ?y _] => rewrite H
        end;
        cbn [Core.eval_bin option_map StringOps4.heap_execute StringOps4.H.eval_expr];
        norm_w;
        unfold StringOps4.write_register;
        match goal with
        | |- context [StringOps4.assign_local x ?v ?r] =>
            let Ha := fresh "Ha" in
            let Ht := fresh "Ht" in
            destruct (assign_reg_typed_ok types r x _ v types_nodup Hregister_types
                        ltac:(repeat (try (left; reflexivity); right))
                        ltac:(exact I)
                        ltac:(cbn [Memory.typed Words.typed Words.kind_eqb
                                   Words.value_kind Words.value_integer];
                              norm_w; try assumption; reflexivity))
              as [_ [Ha Ht]];
            rewrite Ha;
            clear Ha Hregister_types;
            rename Ht into Hregister_types;
            cbn [GoEffects.on_normal]
        end)
  | |- GoEffectsExt.wp ?prog _ _ _ _ _ (E.HSeq (E.HLoad ?x _) _) _ _ _ _ =>
      first
      [ match goal with H : E.types prog = _ |- _ => idtac end
      | let Ht := fresh "Hprog_types" in
        assert (Ht : E.types prog = [("StringKeyIndex", ski_type)])
          by (vm_compute; reflexivity)
      | let ts := eval vm_compute in (E.types prog) in
        let Ht := fresh "Hprog_types" in
        assert (Ht : E.types prog = ts) by (vm_compute; reflexivity) ];
      simple apply wp_hseq_step;
      simple eapply (wp_hload_reg_step _ _ _ _ _ _ types x);
      [ reflexivity
      | exact types_nodup
      | exact Hregister_types
      | repeat (try (left; reflexivity); right)
      | first [ exact I | reflexivity ]
      | cbn [E.lower_place];
        unfold E.lower_expr;
        cbn [E.eval_expr];
        repeat (rewrite GoEffects.lookup_update; cbn [String.eqb Ascii.eqb Bool.eqb]);
        repeat match goal with
        | H : H.lookup ?y _ = Some _ |- context [H.lookup ?y _] => rewrite H
        end;
        cbn [H.resolve_place H.eval_expr E.heap_program H.types];
        match goal with H : E.types prog = _ |- _ => rewrite H end;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        lazymatch goal with
        | |- context [Memory.type_at (?h ++ [Memory.Object ?ty ?obj_val])%list
                        (Memory.Addr (S (List.length ?h)) [])] =>
            let Hrec := fresh "Hrec_b" in
            first
            [ match goal with
              | H : Memory.typed ty obj_val = true |- _ => pose proof H as Hrec
              end
            | assert (Hrec : Memory.typed ty obj_val = true)
                by (first
                    [ apply ski_rec_typed; first [ assumption | fast_lia ]
                    | prove_rec_typed ]) ];
            rewrite (type_at_snoc h ty obj_val [] Hrec);
            cbn [Memory.type_path];
            first
            [ rewrite (Memory.type_equal_refl _)
            | match goal with
              | |- context [Memory.type_equal ?t1 ?t2] =>
                  replace (Memory.type_equal t1 t2) with true
                    by (vm_compute; reflexivity)
              end ];
            cbv iota;
            unfold H.checked_address, Memory.field_address, Memory.address_at;
            cbv zeta beta iota;
            repeat lazymatch goal with
            | |- context [Memory.load (h ++ [Memory.Object ty obj_val])%list _] =>
                cbn [Memory.append_address app];
                rewrite (load_snoc h ty obj_val _ Hrec);
                cbn [ski_rec Memory.read_path Memory.child_read Memory.field_read
                     String.eqb Ascii.eqb Bool.eqb Memory.bind];
                cbv zeta beta iota
            end;
            cbn [Memory.append_address app];
            reflexivity
        | Hnth : nth_error ?h0 ?idx = Some (Memory.Object ?ty ?obj_val) |-
            context [Memory.type_at (?h0 ++ [?tail_obj])%list (Memory.Addr (S ?idx) [])] =>
            let Hnth_app := fresh "Hnth_app" in
            let Hrec := fresh "Hrec_b" in
            pose proof (nth_error_app_some h0 [tail_obj] idx _ Hnth) as Hnth_app;
            first
            [ match goal with
              | H : Memory.typed ty obj_val = true |- _ => pose proof H as Hrec
              end
            | assert (Hrec : Memory.typed ty obj_val = true)
                by (first
                    [ apply ski_rec_typed; first [ assumption | fast_lia ]
                    | prove_rec_typed ]) ];
            rewrite (type_at_nth (h0 ++ [tail_obj])%list idx ty obj_val [] Hnth_app Hrec);
            cbn [Memory.type_path];
            first
            [ rewrite (Memory.type_equal_refl _)
            | match goal with
              | |- context [Memory.type_equal ?t1 ?t2] =>
                  replace (Memory.type_equal t1 t2) with true
                    by (vm_compute; reflexivity)
              end ];
            cbv iota;
            unfold H.checked_address, Memory.field_address, Memory.address_at;
            cbv zeta beta iota;
            repeat lazymatch goal with
            | |- context [Memory.load (h0 ++ [tail_obj])%list _] =>
                cbn [Memory.append_address app];
                rewrite (load_nth (h0 ++ [tail_obj])%list idx ty obj_val _ Hnth_app Hrec);
                cbn [ski_rec Memory.read_path Memory.child_read Memory.field_read
                     String.eqb Ascii.eqb Bool.eqb Memory.bind];
                cbv zeta beta iota
            end;
            cbn [Memory.append_address app];
            reflexivity
        | Hnth : nth_error ?h ?idx = Some (Memory.Object ?ty ?obj_val) |-
            context [Memory.type_at ?h (Memory.Addr (S ?idx) [])] =>
            let Hrec := fresh "Hrec_b" in
            first
            [ match goal with
              | H : Memory.typed ty obj_val = true |- _ => pose proof H as Hrec
              end
            | assert (Hrec : Memory.typed ty obj_val = true)
                by (first
                    [ apply ski_rec_typed; first [ assumption | fast_lia ]
                    | prove_rec_typed ]) ];
            rewrite (type_at_nth h idx ty obj_val [] Hnth Hrec);
            cbn [Memory.type_path];
            first
            [ rewrite (Memory.type_equal_refl _)
            | match goal with
              | |- context [Memory.type_equal ?t1 ?t2] =>
                  replace (Memory.type_equal t1 t2) with true
                    by (vm_compute; reflexivity)
              end ];
            cbv iota;
            unfold H.checked_address, Memory.field_address, Memory.address_at;
            cbv zeta beta iota;
            repeat lazymatch goal with
            | |- context [Memory.load h _] =>
                cbn [Memory.append_address app];
                rewrite (load_nth h idx ty obj_val _ Hnth Hrec);
                cbn [ski_rec Memory.read_path Memory.child_read Memory.field_read
                     String.eqb Ascii.eqb Bool.eqb Memory.bind];
                cbv zeta beta iota
            end;
            cbn [Memory.append_address app];
            reflexivity
        end
      | lazymatch goal with
        | |- Memory.load (?h ++ [Memory.Object ?ty ?obj_val])%list
               (Memory.Addr (S (List.length ?h)) _) = _ =>
            let Hrec := fresh "Hrec_b" in
            first
            [ match goal with
              | H : Memory.typed ty obj_val = true |- _ => pose proof H as Hrec
              end
            | assert (Hrec : Memory.typed ty obj_val = true)
                by (first
                    [ apply ski_rec_typed; first [ assumption | fast_lia ]
                    | prove_rec_typed ]) ];
            rewrite (load_snoc h ty obj_val _ Hrec);
            cbn [ski_rec Memory.read_path Memory.child_read Memory.field_read
                 String.eqb Ascii.eqb Bool.eqb Memory.bind];
            reflexivity
        | Hnth : nth_error ?h0 ?idx = Some (Memory.Object ?ty ?obj_val) |-
            Memory.load (?h0 ++ [?tail_obj])%list (Memory.Addr (S ?idx) _) = _ =>
            let Hnth_app := fresh "Hnth_app" in
            let Hrec := fresh "Hrec_b" in
            pose proof (nth_error_app_some h0 [tail_obj] idx _ Hnth) as Hnth_app;
            first
            [ match goal with
              | H : Memory.typed ty obj_val = true |- _ => pose proof H as Hrec
              end
            | assert (Hrec : Memory.typed ty obj_val = true)
                by (first
                    [ apply ski_rec_typed; first [ assumption | fast_lia ]
                    | prove_rec_typed ]) ];
            rewrite (load_nth (h0 ++ [tail_obj])%list idx ty obj_val _ Hnth_app Hrec);
            cbn [ski_rec Memory.read_path Memory.child_read Memory.field_read
                 String.eqb Ascii.eqb Bool.eqb Memory.bind];
            reflexivity
        | Hnth : nth_error ?h ?idx = Some (Memory.Object ?ty ?obj_val) |-
            Memory.load ?h (Memory.Addr (S ?idx) _) = _ =>
            let Hrec := fresh "Hrec_b" in
            first
            [ match goal with
              | H : Memory.typed ty obj_val = true |- _ => pose proof H as Hrec
              end
            | assert (Hrec : Memory.typed ty obj_val = true)
                by (first
                    [ apply ski_rec_typed; first [ assumption | fast_lia ]
                    | prove_rec_typed ]) ];
            rewrite (load_nth h idx ty obj_val _ Hnth Hrec);
            cbn [ski_rec Memory.read_path Memory.child_read Memory.field_read
                 String.eqb Ascii.eqb Bool.eqb Memory.bind];
            reflexivity
        end
      | first
        [ assumption
        | apply ski_rec_typed; first [ assumption | fast_lia ]
        | cbn [Memory.typed Words.typed Words.kind_eqb
               Words.value_kind Words.value_integer];
          norm_w; try assumption; reflexivity ]
      | let Ht := fresh "Ht" in
        intros Ht;
        clear Hregister_types;
        rename Ht into Hregister_types;
        cbn [GoEffects.on_normal];
        cbv beta ]
  end.

(**
  [step_bsearch_alloc] allocates a temporary [StringKeyIndex] slot inside a
  binary-search loop while refreshing [reg_typed_map].

  Takes [types] ([list (string * Memory.mem_type)]) which lists tracked locals.
  Takes [types_nodup] ([NoDup (map fst types)]) which witnesses unique names.
  Takes [reg] ([string]) which is the pointer register name.
  Takes [Hregister_types] ([ident]) which names the [reg_typed_map] hypothesis.
*)
Ltac step_bsearch_alloc types types_nodup reg Hregister_types :=
  in_seq ltac:(
    cbn [GoEffectsExt.wp];
    unfold GoEffects.prim;
    cbn [H.execute H.write_register E.heap_program H.types];
    lazymatch goal with
    | |- context [E.types ?prog] =>
        first
        [ match goal with
          | H : E.types prog = _ |- _ => rewrite H
          end
        | let Ht := fresh "Hprog_types" in
          assert (Ht : E.types prog = [("StringKeyIndex", ski_type)])
            by (vm_compute; reflexivity);
          rewrite Ht
        | let ts := eval vm_compute in (E.types prog) in
          let Ht := fresh "Hprog_types" in
          assert (Ht : E.types prog = ts) by (vm_compute; reflexivity);
          rewrite Ht ]
    end;
    cbn [H.lookup String.eqb Ascii.eqb Bool.eqb Memory.allocate];
    unfold H.write_register;
    match goal with
    | |- context [H.assign_local reg ?v ?r] =>
        let Ha := fresh "Ha" in
        let Ht := fresh "Ht" in
        destruct (assign_reg_typed_ok types r reg
                    (Memory.Pointer "StringKeyIndex") v types_nodup Hregister_types
                    ltac:(repeat (try (left; reflexivity); right))
                    I ltac:(reflexivity))
          as [Ha [_ Ht]];
        rewrite Ha;
        clear Ha Hregister_types;
        rename Ht into Hregister_types;
        cbn [GoEffects.on_normal]
    end).

(**
  [step_bsearch_store_ski] stores a [ski_rec] copy into the freshly allocated
  [StringKeyIndex] slot at the tail of the heap.
*)
Ltac step_bsearch_store_ski :=
  in_seq ltac:(
    cbn [GoEffectsExt.wp];
    unfold GoEffects.prim;
    cbn [E.lower_place];
    unfold E.lower_expr;
    cbn [E.eval_expr];
    norm_w;
    cbn [H.execute H.eval_expr];
    unfold H.with_place;
    cbn [H.resolve_place H.eval_expr E.heap_program H.types];
    lazymatch goal with
    | |- context [E.types ?prog] =>
        first
        [ match goal with
          | H : E.types prog = _ |- _ => rewrite H
          end
        | let Ht := fresh "Hprog_types" in
          assert (Ht : E.types prog = [("StringKeyIndex", ski_type)])
            by (vm_compute; reflexivity);
          rewrite Ht
        | let ts := eval vm_compute in (E.types prog) in
          let Ht := fresh "Hprog_types" in
          assert (Ht : E.types prog = ts) by (vm_compute; reflexivity);
          rewrite Ht ]
    end;
    cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
    lazymatch goal with
    | |- context [Memory.type_at (?h ++ [Memory.Object ?ty ?old_val])%list
                    (Memory.Addr (S (List.length ?h)) [])] =>
        let Hzero := fresh "Hzero" in
        assert (Hzero : Memory.typed ty old_val = true) by (vm_compute; reflexivity);
        rewrite (type_at_snoc h ty old_val [] Hzero);
        cbn [Memory.type_path];
        first
        [ rewrite (Memory.type_equal_refl _)
        | match goal with
          | |- context [Memory.type_equal ?t1 ?t2] =>
              replace (Memory.type_equal t1 t2) with true
                by (vm_compute; reflexivity)
          end ];
        cbv iota;
        lazymatch goal with
        | |- context [Memory.store _ (Memory.Addr (S (List.length h)) []) ?new_val] =>
            let Hnew := fresh "Hski_new" in
            assert (Hnew : Memory.typed ty new_val = true)
              by (apply ski_rec_typed; first [ assumption | fast_lia ]);
            rewrite (store_snoc h ty old_val [] new_val new_val Hzero eq_refl Hnew);
            cbv iota;
            clear Hzero
        end
    end;
    cbn [GoEffects.on_normal]).

(**
  [open_user_call] opens one user-defined [E.HCall] inside a binary-search loop
  by evaluating its arguments and preparing the callee in dedicated side goals,
  leaving only the callee precondition and continuation obligation.
*)
Ltac open_user_call :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      simple apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  simple apply wp_hseq_step;
  simple eapply wp_hcall_user_step;
  [ vm_compute; reflexivity
  | vm_compute; reflexivity
  | vm_compute; reflexivity
  | vm_compute; reflexivity
  | cbn [E.eval_values E.eval_expr];
    repeat (rewrite GoEffects.lookup_update; cbn [String.eqb Ascii.eqb Bool.eqb]);
    repeat match goal with
    | H : H.lookup ?y _ = Some _ |- context [H.lookup ?y _] => rewrite H
    end;
    cbn [option_map];
    reflexivity
  | prep_call;
    match goal with
    | |- context [H.values_match ?vs ?ts] =>
        replace (H.values_match vs ts) with true
          by (unfold H.values_match;
              cbn [Memory.typed Words.typed Words.kind_eqb
                   Words.value_kind Words.value_integer andb];
              norm_w;
              rw_iface_typed_unfolded;
              cbn [andb];
              repeat match goal with
              | H : Memory.scalar_valid Core.TInt (Core.VInt _) = true |- _ => rewrite H
              | H : Memory.string_valid _ = true |- _ => rewrite H
              end;
              first
              [ reflexivity
              | repeat match goal with
                | |- context [Memory.scalar_valid Core.TInt (Core.VInt ?z)] =>
                    rewrite (GoEffectsExt.scalar_valid_int64_ext z
                               ltac:(unfold Core.int64_half; fast_lia))
                end;
                cbn [andb];
                reflexivity ])
    end;
    cbv iota;
    reflexivity
  | cbn [E.function_results] ].

(**
  [step_bsearch_update_bound] executes the [low] or [high] bound update and
  trailing [E.HSkip] at the end of a binary-search loop body.

  Takes [types] ([list (string * Memory.mem_type)]) which lists tracked locals.
  Takes [types_nodup] ([NoDup (map fst types)]) which witnesses unique names.
  Takes [Hregister_types] ([ident]) which names the [reg_typed_map] hypothesis.
*)
Ltac step_bsearch_update_bound types types_nodup Hregister_types :=
  apply wp_hassign_step;
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
  cbn [StringOps4.heap_execute E.eval_expr StringOps4.H.eval_expr
       Core.eval_bin option_map Nat.leb];
  norm_w;
  cbn [Core.eval_bin option_map StringOps4.heap_execute StringOps4.H.eval_expr];
  norm_w;
  unfold StringOps4.write_register;
  match goal with
  | |- context [StringOps4.assign_local ?nm ?v ?r] =>
      let Ha := fresh "Ha_u" in
      let Ht := fresh "Ht_u" in
      destruct (assign_reg_typed_ok types r nm (Memory.Scalar Core.TInt) v
                  types_nodup Hregister_types
                  ltac:(repeat (try (left; reflexivity); right))
                  I ltac:(cbn [Memory.typed]; norm_w; reflexivity))
        as [_ [Ha Ht]];
      rewrite Ha;
      clear Ha Hregister_types;
      rename Ht into Hregister_types;
      cbn [GoEffects.on_normal];
      cbv beta;
      apply wp_hskip_step;
      cbn [GoEffects.on_normal]
  end.
