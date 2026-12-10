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

From Stdlib Require Import ZArith String Bool List Lia Ascii.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.wire Require Import
  SearchHelpers SearchCore SearchStep SearchKeyAtStep SearchBSearch.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [string_bytes_range] proves that every byte read from [StringOps.bytes] (or
  the default [0] past the end) lies within [[0, 256)].

  Takes [str] ([string]) which is the inspected string value.
  Takes [index] ([nat]) which is the byte offset to inspect.
*)
Lemma string_bytes_range str index :
  0 <= nth index (StringOps.bytes str) 0 < 256.
Proof.
  unfold StringOps.bytes.
  destruct (lt_dec index (List.length (list_ascii_of_string str))) as [Hlt | Hge].
  - assert (Hin :
      In (nth index
            (map (fun ch => Z.of_nat (Ascii.nat_of_ascii ch))
               (list_ascii_of_string str))
            0)
         (map (fun ch => Z.of_nat (Ascii.nat_of_ascii ch))
            (list_ascii_of_string str))).
    {
      apply nth_In.
      rewrite length_map.
      exact Hlt.
    }
    apply in_map_iff in Hin as [ch [<- _]].
    apply StringOps.byte_range.
  - rewrite nth_overflow by (rewrite length_map; lia).
    lia.
Qed.

(**
  [step_cmp_reg] executes one integer register assignment inside
  [CompareBytesString] while refreshing the [reg_typed_map cmp_types] witness.

  Takes [typed_hyp] ([ident]) which names the current [reg_typed_map]
  hypothesis to update.
*)
Ltac step_cmp_reg typed_hyp :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HAssign ?reg _) _) _ _ _ _ =>
      in_seq ltac:(
        apply wp_hassign_step;
        unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
        cbn [StringOps4.heap_execute E.eval_expr StringOps4.H.eval_expr
             Core.eval_bin option_map Nat.leb];
        repeat match goal with
        | H : H.lookup ?key _ = Some _ |- context [H.lookup ?key _] => rewrite H
        end;
        norm_w;
        cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
        unfold StringOps4.write_register;
        match goal with
        | |- context [StringOps4.assign_local reg ?val ?env] =>
            let Ha := fresh "Ha" in
            let Ht := fresh "Ht" in
            destruct (assign_reg_typed_ok cmp_types env reg
                        (Memory.Scalar Core.TInt) val cmp_types_nodup typed_hyp
                        ltac:(repeat (try (left; reflexivity); right))
                        I ltac:(cbn [Memory.typed]; norm_w; reflexivity))
              as [_ [Ha Ht]];
            rewrite Ha;
            clear Ha typed_hyp;
            rename Ht into typed_hyp;
            cbn [GoEffects.on_normal]
        end)
  end.

(**
  [prove_compare_vc] discharges the verification condition of an internal
  [CompareBytesString] callee against [internal_compare_spec].
*)
Ltac prove_compare_vc :=
  unfold GoEffectsExt.fn_vc_h;
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb];
  split; [reflexivity |];
  intros args vals env0 Hargs Hprep heap Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  destruct (H.lookup "left" args) as [vl |] eqn:Hvl;
    cbn in Hargs; [| discriminate];
  destruct (H.lookup "right" args) as [vr |] eqn:Hvr;
    cbn in Hargs; [| discriminate];
  injection Hargs as <-;
  let Hvalues_match := fresh "Hvalues_match" in
  open_prep_fn Hprep Hvalues_match;
  destruct Hpre as (vl0 & str & Hleft_entry & Hreference_entry & Hon_l & Hs_v);
  rewrite Hvl in Hleft_entry; injection Hleft_entry as <-;
  rewrite Hvr in Hreference_entry; injection Hreference_entry as ->;
  pose proof (string_valid_length str Hs_v) as Hs_r;
  open_seq;
  cbn [GoEffectsExt.wp E.eval_values E.eval_expr
       H.lookup String.eqb Ascii.eqb Bool.eqb];
  eval_call_dispatch;
  unfold GoEffectsExt.swp5;
  intros g1;
  destruct (own_owned_or_nil g1 heap vl Hon_l)
    as (vl' & h1 & -> & Hleft_owned_after_own & _ &
        Hcontents_after_first_own & Hslots_after_first_own);
  cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
       StringOps4.assign_local H.lookup H.update
       String.eqb Ascii.eqb Bool.eqb];
  rewrite (same_shape_interface vl vl'
             (proj1 (proj1 Hon_l)) (proj1 (proj1 Hleft_owned_after_own)));
  cbn [orb GoEffects.on_normal];
  close_seq;
  destruct (proj1 Hleft_owned_after_own)
    as (Hleft_len_bound & Hle_l & Hlt_l & Hcap_l & Hein_l);
  unfold Core.int64_half in Hlt_l, Hs_r;
  repeat progress step_wp_basic;
  in_seq ltac:(
    cbn [GoEffectsExt.wp E.eval_values E.eval_expr
         H.lookup String.eqb Ascii.eqb Bool.eqb];
    eval_call_dispatch;
    unfold GoEffectsExt.swp;
    cbn [StringOps.eval GoEffectsExt.w_local Nat.leb StringOps4.assign_local
         H.lookup H.update String.eqb Ascii.eqb Bool.eqb Memory.value_valid];
    norm_w;
    cbn [GoEffects.on_normal]);
  repeat progress step_wp_basic;
  open_wp_if;
  destruct (Z.ltb_spec (StringOps.length str)
              (Z.of_nat (SliceOps.len (SliceOps.hdr_raw vl'))));
  (repeat progress step_wp_basic;
   apply wp_hseq_step;
   apply wp_hfor_step;
   cbn [GoEffects.inv_lookup];
   match goal with
   | |- context [GoEffects.stmt_eqb ?s1 ?s2] =>
       replace (GoEffects.stmt_eqb s1 s2) with true by (vm_compute; reflexivity)
   end;
   split;
   [ eexists vl', str, 0, _;
     ssplit;
     [ reflexivity | reflexivity | reflexivity | reflexivity | .. ];
     try reflexivity;
     try exact Hleft_owned_after_own;
     try exact Hs_v;
     try exact Hcontents_after_first_own;
     try exact Hslots_after_first_own;
     try lia;
     intros reg mem_ty Hreg;
     repeat destruct Hreg as [Hreg | Hreg];
     try contradiction;
     (injection Hreg as <- <-;
      norm_w;
      cbn [H.lookup H.update String.eqb Ascii.eqb Bool.eqb];
      try exact I;
      cbn [Memory.typed];
      norm_w;
      reflexivity)
   | intros env1 h2
       (vl2 & s2 & idx & limit &
        Hleft_loop_lookup & Hright_loop_lookup &
        Hlimit_register & Hindex_register &
        Hreg_left_len_absent & Hreg_right_len_absent &
        Hreg_left_len_cmp_absent & Hreg_right_len_cmp_absent &
        Hleft_loop_owned & Hright_loop_valid & Hin & Hnl & Hns &
        Hregister_types & Hcontents_after_second_own & Hslots_after_second_own) _;
     pose proof (string_valid_length s2 Hright_loop_valid) as Hright_loop_length;
     destruct (proj1 Hleft_loop_owned)
       as (_ & Hleft_len_le_cap & Hleft_cap_lt_max &
           Hleft_cap_in_block & Hleft_bytes_in_range);
     unfold Core.int64_half in Hleft_cap_lt_max, Hright_loop_length;
     cbn [E.eval_expr Core.eval_bin option_map];
     rewrite Hindex_register, Hlimit_register;
     cbn [Core.eval_bin option_map];
     destruct (Z.ltb_spec idx limit) as [Hlt | Hge];
     [ step_cmp_reg Hregister_types;
       let b1 := fresh "b1" in
       let b2 := fresh "b2" in
       open_seq;
       cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
       eval_call_dispatch;
       norm_w;
       rewrite Hleft_loop_lookup;
       cbv iota;
       unfold GoEffectsExt.swp5;
       intro;
       cbn [SliceOps.eval];
       unfold SliceOps.in_range;
       replace ((0 <=? idx) &&
                (idx <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw vl2))))%bool
         with true
         by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; lia);
       cbv iota;
       set (b1 := nth (SliceOps.off (SliceOps.hdr_raw vl2) + Z.to_nat idx)
                    (SliceOps.contents h2 (SliceOps.blk (SliceOps.hdr_raw vl2))) 0)
         in *;
       assert (Hleft_byte_range : 0 <= b1 < 256)
         by (unfold b1; apply SliceOps.elems_in_nth; [lia | exact Hleft_bytes_in_range]);
       unfold SliceOps.vint;
       cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results];
       destruct (assign_reg_typed_ok cmp_types _ "#t7"
                   (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt b1))
                   cmp_types_nodup Hregister_types
                   ltac:(repeat (try (left; reflexivity); right))
                   I ltac:(cbn [Memory.typed]; norm_w; reflexivity))
         as [_ [Hassign_left_byte Htypes_after_left_byte]];
       rewrite Hassign_left_byte;
       clear Hassign_left_byte Hregister_types;
       rename Htypes_after_left_byte into Hregister_types;
       cbn [GoEffects.on_normal];
       close_seq;
       open_seq;
       cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
       eval_call_dispatch;
       norm_w;
       rewrite Hright_loop_lookup;
       cbv iota;
       unfold GoEffectsExt.swp;
       cbn [StringOps.eval];
       unfold StringOps.in_bounds;
       replace ((0 <=? idx) && (idx <? StringOps.length s2))%bool
         with true
         by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; lia);
       cbv iota;
       set (b2 := nth (Z.to_nat idx) (StringOps.bytes s2) 0) in *;
       pose proof (string_bytes_range s2 (Z.to_nat idx)) as Hright_byte_range;
       cbn [GoEffectsExt.w_local Nat.leb];
       destruct (assign_reg_typed_ok cmp_types _ "#t8"
                   (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt b2))
                   cmp_types_nodup Hregister_types
                   ltac:(repeat (try (left; reflexivity); right))
                   I ltac:(cbn [Memory.typed]; norm_w; reflexivity))
         as [_ [Hassign_right_byte Htypes_after_right_byte]];
       rewrite Hassign_right_byte;
       clear Hassign_right_byte Hregister_types;
       rename Htypes_after_right_byte into Hregister_types;
       cbn [GoEffects.on_normal];
       close_seq;
       open_wp_if;
       norm_w;
       destruct (Z.eqb_spec b1 b2) as [-> | Hneq];
       cbn [Bool.eqb];
       [ apply wp_hskip_step;
         cbn [GoEffects.on_normal];
         cbv beta;
         apply wp_hassign_step;
         unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
         cbn [StringOps4.heap_execute E.eval_expr
              StringOps4.H.eval_expr Core.eval_bin option_map Nat.leb];
         norm_w;
         rewrite Hindex_register;
         cbn [Core.eval_bin option_map];
         norm_w;
         cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
         unfold StringOps4.write_register;
         destruct (assign_reg_typed_ok cmp_types _ "#t6"
                     (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt (idx + 1)))
                     cmp_types_nodup Hregister_types
                     ltac:(repeat (try (left; reflexivity); right))
                     I ltac:(cbn [Memory.typed]; norm_w; reflexivity))
           as [_ [Hassign_index_inc Htypes_after_index_inc]];
         rewrite Hassign_index_inc;
         clear Hassign_index_inc Hregister_types;
         rename Htypes_after_index_inc into Hregister_types;
         cbn [GoEffects.on_normal];
         exists vl2, s2, (idx + 1), limit;
         ssplit;
         norm_w;
         try assumption;
         try reflexivity;
         lia
       | in_seq ltac:(
           cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
           eval_call_dispatch;
           norm_w;
           rewrite Hleft_loop_lookup;
           cbv iota;
           unfold GoEffectsExt.swp5;
           intro;
           cbn [SliceOps.eval];
           unfold SliceOps.in_range;
           replace ((0 <=? idx) &&
                    (idx <? Z.of_nat (SliceOps.len (SliceOps.hdr_raw vl2))))%bool
             with true
             by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; lia);
           cbv iota;
           fold b1;
           unfold SliceOps.vint;
           cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results];
           destruct (assign_reg_typed_ok cmp_types _ "#t9"
                       (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt b1))
                       cmp_types_nodup Hregister_types
                       ltac:(repeat (try (left; reflexivity); right))
                       I ltac:(cbn [Memory.typed]; norm_w; reflexivity))
             as [_ [Hassign_left_diff_byte Htypes_after_left_diff_byte]];
           rewrite Hassign_left_diff_byte;
           clear Hassign_left_diff_byte Hregister_types;
           rename Htypes_after_left_diff_byte into Hregister_types;
           cbn [GoEffects.on_normal]);
         in_seq ltac:(
           cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
           eval_call_dispatch;
           norm_w;
           rewrite Hright_loop_lookup;
           cbv iota;
           unfold GoEffectsExt.swp;
           cbn [StringOps.eval];
           unfold StringOps.in_bounds;
           replace ((0 <=? idx) && (idx <? StringOps.length s2))%bool
             with true
             by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; lia);
           cbv iota;
           fold b2;
           cbn [GoEffectsExt.w_local Nat.leb];
           destruct (assign_reg_typed_ok cmp_types _ "#t10"
                       (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt b2))
                       cmp_types_nodup Hregister_types
                       ltac:(repeat (try (left; reflexivity); right))
                       I ltac:(cbn [Memory.typed]; norm_w; reflexivity))
             as [_ [Hassign_right_diff_byte Htypes_after_right_diff_byte]];
           rewrite Hassign_right_diff_byte;
           clear Hassign_right_diff_byte Hregister_types;
           rename Htypes_after_right_diff_byte into Hregister_types;
           cbn [GoEffects.on_normal]);
         open_wp_if;
         norm_w;
         destruct (Z.ltb_spec b1 b2);
         (try (apply wp_hskip_step; cbn [GoEffects.on_normal]; cbv beta);
          apply wp_hreturn_step;
          cbn [E.eval_values E.eval_expr GoEffects.ret_post GoEffects.arity
               GoEffects.spec_post];
          unfold H.values_match;
          cbn [andb];
          split;
          [ vm_compute; reflexivity
          | eexists; ssplit;
            try reflexivity;
           try exact Hcontents_after_second_own;
           try exact Hslots_after_second_own;
            lia ]) ]
     | let close_cmp_ret :=
         lazymatch goal with
         | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HReturn _) _) _ _ _ _ =>
             apply wp_hseq_step; apply wp_hreturn_step
         | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HReturn _) _ _ _ _ =>
             apply wp_hreturn_step
         | |- GoEffectsExt.wp _ _ _ _ _ _ E.HSkip _ _ _ _ =>
             apply wp_hskip_step; cbn [GoEffects.on_normal]; cbv beta;
             apply wp_hreturn_step
         end;
         cbn [E.eval_values E.eval_expr GoEffects.ret_post GoEffects.arity
              GoEffects.spec_post];
         unfold H.values_match;
         cbn [andb];
         split;
         [ vm_compute; reflexivity
         | eexists; ssplit;
           try reflexivity;
           try exact Hcontents_after_second_own;
           try exact Hslots_after_second_own;
           lia ] in
       cbn [GoEffects.on_normal];
       cbv beta;
       in_seq ltac:(
         cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
         eval_call_dispatch;
         rewrite Hleft_loop_lookup;
         cbn [option_map];
         cbv iota;
         unfold GoEffectsExt.swp5;
         intro;
         cbn [SliceOps.eval];
         unfold SliceOps.vint;
         cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results];
         unfold StringOps4.assign_local;
         rewrite Hreg_left_len_absent;
         cbn [Memory.value_valid];
         norm_w;
         cbn [GoEffects.on_normal]);
       in_seq ltac:(
         cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
         eval_call_dispatch;
         norm_w;
         rewrite Hright_loop_lookup;
         cbn [option_map];
         cbv iota;
         unfold GoEffectsExt.swp;
         cbn [StringOps.eval GoEffectsExt.w_local Nat.leb];
         unfold StringOps4.assign_local;
         norm_w;
         rewrite Hreg_right_len_absent;
         cbn [Memory.value_valid];
         norm_w;
         cbn [GoEffects.on_normal]);
       open_wp_if;
       norm_w;
       destruct (Z.ltb_spec (Z.of_nat (SliceOps.len (SliceOps.hdr_raw vl2)))
                   (StringOps.length s2));
       [ close_cmp_ret |];
       apply wp_hskip_step;
       cbn [GoEffects.on_normal];
       in_seq ltac:(
         cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
         eval_call_dispatch;
         norm_w;
         rewrite Hleft_loop_lookup;
         cbn [option_map];
         cbv iota;
         unfold GoEffectsExt.swp5;
         intro;
         cbn [SliceOps.eval];
         unfold SliceOps.vint;
         cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results];
         unfold StringOps4.assign_local;
         norm_w;
         rewrite Hreg_left_len_cmp_absent;
         cbn [Memory.value_valid];
         norm_w;
         cbn [GoEffects.on_normal]);
       in_seq ltac:(
         cbn [GoEffectsExt.wp E.eval_values E.eval_expr];
         eval_call_dispatch;
         norm_w;
         rewrite Hright_loop_lookup;
         cbn [option_map];
         cbv iota;
         unfold GoEffectsExt.swp;
         cbn [StringOps.eval GoEffectsExt.w_local Nat.leb];
         unfold StringOps4.assign_local;
         norm_w;
         rewrite Hreg_right_len_cmp_absent;
         cbn [Memory.value_valid];
         norm_w;
         cbn [GoEffects.on_normal]);
       open_wp_if;
       norm_w;
       destruct (Z.ltb_spec (StringOps.length s2)
                   (Z.of_nat (SliceOps.len (SliceOps.hdr_raw vl2))));
       close_cmp_ret ] ]).
