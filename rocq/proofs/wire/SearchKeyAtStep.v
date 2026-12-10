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
From Proofs.proofs.wire Require Import SearchHelpers SearchCore SearchStep.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [no_touch_ext] conservatively checks that a statement preserves every local
  variable listed in [keys] while allowing slice/string intrinsics and
  strictly lower-ranked user calls.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current caller rank level.
  Takes [keys] ([list string]) which are the protected local names.
  Takes [stmt] ([E.stmt]) which is the statement to inspect.
*)
Fixpoint no_touch_ext
    (prog : E.program) (ranks : string -> GoEffectsTotal.rank)
    (level : nat) (keys : list string) (stmt : E.stmt) : bool :=
  match stmt with
  | E.HSkip | E.HReturn _ | E.HBreak | E.HStore _ _ => true
  | E.HAssign name _ | E.HNumeric name _ _ | E.HAllocate name _ | E.HLoad name _ =>
      forallb (fun key => negb (String.eqb key name)) keys
  | E.HSeq first second | E.HIf _ first second =>
      no_touch_ext prog ranks level keys first &&
      no_touch_ext prog ranks level keys second
  | E.HCall names callee _ =>
      let ok_names :=
        forallb (fun key => negb (existsb (String.eqb key) names)) keys in
      match SliceOps.slice_call prog callee,
            StringOps3.string_call prog callee,
            StringOps2.string_call prog callee,
            StringOps.string_call prog callee with
      | Some _, _, _, _
      | None, Some _, _, _
      | None, None, Some _, _
      | None, None, None, Some _ => ok_names
      | None, None, None, None   =>
          ok_names && Nat.ltb (GoEffectsTotal.rank_level (ranks callee)) level
      end
  | _ => false
  end.

(**
  [twp_no_touch_ext] proves a total weakest precondition under [specs] for any
  statement accepted by [no_touch_ext], threading preservation of all local
  variables in [keys] to the normal postcondition.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current caller rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [keys] ([list string]) which are the protected local names.
  Takes [stmt] ([E.stmt]) which is the statement under proof.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [env] ([E.env]) which is the initial local environment.
  Takes [heap] ([Memory.heap]) which is the initial heap.
*)
Lemma twp_no_touch_ext prog specs ranks level caller_meas invs meas
    keys stmt post env heap :
  no_touch_ext prog ranks level keys stmt = true ->
  (forall callee args h,
     Nat.ltb (GoEffectsTotal.rank_level (ranks callee)) level = true ->
     GoEffects.spec_pre (specs callee) args h) ->
  (forall env' heap',
     (forall key, In key keys -> H.lookup key env' = H.lookup key env) ->
     GoEffects.on_normal post env' heap') ->
  (forall env' heap', GoEffects.on_break post env' heap') ->
  GoEffectsTotal.twp prog specs ranks level
    caller_meas invs meas stmt post (fun _ _ => True) env heap.
Proof.
  revert post env heap.
  induction stmt;
    cbn [no_touch_ext GoEffectsTotal.twp];
    intros post env heap Hnt Hsp Hnorm Hbrk;
    try discriminate.
  - apply Hnorm.
    intros key _.
    reflexivity.
  - unfold GoEffectsExt.prim4.
    match goal with
    | |- context [GoEffectsExt.hexec ?lv ?p0 ?st0 env heap] =>
        destruct (GoEffectsExt.hexec lv p0 st0 env heap)
          as [? env' ? ? ? heap' | ? ? ? | err ? | ? ?] eqn:Hexec;
        try exact I; [| destruct err; exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffectsExt.hexec_env lv p0 st0 env heap _ env' _ _ _ heap' _
                 eq_refl Hexec key);
        cbn;
        apply (proj1 (forallb_forall _ _) Hnt) in Hin;
        rewrite Bool.orb_false_r;
        destruct (String.eqb key _); [discriminate | reflexivity]
    end.
  - apply andb_prop in Hnt as [Hno_touch_first Hno_touch_second].
    apply (IHstmt1 _ _ _ Hno_touch_first Hsp).
    + intros env1 heap1 Hkeep_first.
      apply (IHstmt2 _ _ _ Hno_touch_second Hsp).
      * intros env2 heap2 Hkeep_second.
        apply Hnorm.
        intros key Hin.
        rewrite (Hkeep_second key Hin), (Hkeep_first key Hin).
        reflexivity.
      * exact Hbrk.
    + exact Hbrk.
  - apply andb_prop in Hnt as [Hno_touch_first Hno_touch_second].
    repeat match goal with
    | |- match ?expr with _ => _ end => destruct expr; try exact I
    end.
    + exact (IHstmt1 _ _ _ Hno_touch_first Hsp Hnorm Hbrk).
    + exact (IHstmt2 _ _ _ Hno_touch_second Hsp Hnorm Hbrk).
  - exact (Hbrk env heap).
  - match goal with
    | |- match ?expr with _ => _ end => destruct expr; exact I
    end.
  - assert (Hres : forall names results,
              forallb (fun key => negb (existsb (String.eqb key) names)) keys = true ->
              forall env',
                GoEffectsExt.w_results GoEffectsTotal.top_level names results env =
                  Some env' ->
                forall key, In key keys -> H.lookup key env' = H.lookup key env).
    {
      intros names results Hok env' Hwrite key Hin.
      apply (GoEffectsExt.agree_w_results _ _ _ _ _ Hwrite key).
      apply (proj1 (forallb_forall _ _) Hok) in Hin.
      destruct (existsb (String.eqb key) names); [discriminate | reflexivity].
    }
    destruct (SliceOps.slice_call prog code_id) as [op |].
    + match goal with
      | |- match E.eval_values prog ?args env with _ => _ end =>
          destruct (E.eval_values prog args env); [| exact I]
      end.
      unfold GoEffectsExt.swp5.
      intro gen.
      destruct (SliceOps.eval _ op _ heap); try exact I.
      match goal with
      | |- match GoEffectsExt.w_results _ _ ?rs _ with _ => _ end =>
          destruct (GoEffectsExt.w_results GoEffectsTotal.top_level
                      destinations rs env) as [env' |] eqn:Hwrite;
          [apply Hnorm; exact (Hres _ _ Hnt env' Hwrite) | exact I]
      end.
    + destruct (StringOps3.string_call prog code_id) as [op |].
      * match goal with
        | |- match E.eval_values prog ?args env with _ => _ end =>
            destruct (E.eval_values prog args env); [| exact I]
        end.
        unfold GoEffectsExt.swp3.
        destruct (StringOps3.eval op _); try exact I.
        match goal with
        | |- match GoEffectsExt.w_results _ _ ?rs _ with _ => _ end =>
            destruct (GoEffectsExt.w_results GoEffectsTotal.top_level
                        destinations rs env) as [env' |] eqn:Hwrite;
            [apply Hnorm; exact (Hres _ _ Hnt env' Hwrite) | exact I]
        end.
      * destruct (StringOps2.string_call prog code_id) as [op |].
        -- match goal with
           | |- match E.eval_values prog ?args env with _ => _ end =>
               destruct (E.eval_values prog args env); [| exact I]
           end.
           unfold GoEffectsExt.swp2.
           destruct (StringOps2.eval op _); try exact I.
           match goal with
           | |- match GoEffectsExt.w_results _ _ ?rs _ with _ => _ end =>
               destruct (GoEffectsExt.w_results GoEffectsTotal.top_level
                           destinations rs env) as [env' |] eqn:Hwrite;
               [apply Hnorm; exact (Hres _ _ Hnt env' Hwrite) | exact I]
           end.
        -- destruct (StringOps.string_call prog code_id) as [op |].
           ++ match goal with
              | |- match E.eval_values prog ?args env with _ => _ end =>
                  destruct (E.eval_values prog args env); [| exact I]
              end.
              unfold GoEffectsExt.swp.
              destruct (StringOps.eval op _); try exact I.
              destruct destinations as [| dest_name [| ? ?]]; try exact I.
              match goal with
              | |- match GoEffectsExt.w_local _ _ ?val _ with _ => _ end =>
                  destruct (GoEffectsExt.w_local GoEffectsTotal.top_level
                              dest_name val env) as [env' |] eqn:Hwrite;
                  [apply Hnorm;
                   intros key Hin;
                   apply (GoEffectsExt.agree_w_local _ _ _ _ _ Hwrite key);
                   cbn;
                   rewrite Bool.orb_false_r;
                   apply (proj1 (forallb_forall _ _) Hnt) in Hin;
                   cbn in Hin;
                   rewrite Bool.orb_false_r in Hin;
                   destruct (String.eqb key dest_name);
                     [discriminate | reflexivity]
                  | exact I]
              end.
           ++ apply andb_prop in Hnt as [Hok Hlt].
              match goal with
              | |- match E.eval_values prog ?args env with _ => _ end =>
                  destruct (E.eval_values prog args env); [| exact I]
              end.
              destruct (E.prepare_function prog code_id [] _) as [[fn env0] |];
                [| exact I].
              split; [apply Hsp; exact Hlt |].
              split.
              ** cbv delta [GoEffectsTotal.rank_lt].
                 red.
                 rewrite Hlt.
                 exact I.
              ** intros results heap' _.
                 destruct (GoEffectsExt.w_results GoEffectsTotal.top_level
                             destinations results env) as [env' |] eqn:Hwrite.
                 --- apply Hnorm.
                     exact (Hres _ _ Hok env' Hwrite).
                 --- exact I.
  - unfold GoEffects.prim.
    match goal with
    | |- context [H.execute ?p0 ?st0 env [] [] [] heap] =>
        destruct (H.execute p0 st0 env [] [] [] heap)
          as [? env' ? ? ? heap' | ? ? ? | err ? | ? ?] eqn:Hexec;
        try exact I; [| destruct err; exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffects.execute_env p0 st0 env heap _ env' _ _ _ heap' _
                 eq_refl Hexec key);
        cbn;
        apply (proj1 (forallb_forall _ _) Hnt) in Hin;
        rewrite Bool.orb_false_r;
        destruct (String.eqb key _); [discriminate | reflexivity]
    end.
  - unfold GoEffectsExt.prim4.
    match goal with
    | |- context [GoEffectsExt.hexec ?lv ?p0 ?st0 env heap] =>
        destruct (GoEffectsExt.hexec lv p0 st0 env heap)
          as [? env' ? ? ? heap' | ? ? ? | err ? | ? ?] eqn:Hexec;
        try exact I; [| destruct err; exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffectsExt.hexec_env lv p0 st0 env heap _ env' _ _ _ heap' _
                 eq_refl Hexec key);
        cbn;
        apply (proj1 (forallb_forall _ _) Hnt) in Hin;
        rewrite Bool.orb_false_r;
        destruct (String.eqb key _); [discriminate | reflexivity]
    end.
  - unfold GoEffects.prim.
    match goal with
    | |- context [H.execute ?p0 ?st0 env [] [] [] heap] =>
        destruct (H.execute p0 st0 env [] [] [] heap)
          as [? env' ? ? ? heap' | ? ? ? | err ? | ? ?] eqn:Hexec;
        try exact I; [| destruct err; exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffects.execute_env p0 st0 env heap _ env' _ _ _ heap' _
                 eq_refl Hexec key);
        reflexivity
    end.
  - match goal with
    | |- match E.eval_values prog ?args env with _ => _ end =>
        destruct (E.eval_values prog args env); [| exact I]
    end.
    match goal with
    | |- match Numeric.eval ?op _ with _ => _ end =>
        destruct (Numeric.eval op _); try exact I
    end.
    match goal with
    | |- context [H.assign_local ?nm ?val env] =>
        destruct (H.assign_local nm val env) as [env' |] eqn:Hassign;
        [| exact I];
        apply Hnorm;
        intros key Hin;
        apply (GoEffects.agree_assign _ _ _ _ Hassign key);
        cbn;
        apply (proj1 (forallb_forall _ _) Hnt) in Hin;
        rewrite Bool.orb_false_r;
        destruct (String.eqb key nm); [discriminate | reflexivity]
    end.
Qed.

(**
  [twp_no_touch_with_entry] specialises [twp_no_touch_ext] to
  [EntryHeap.with_entry] when the entry function's rank is at least [level]
  and all other specs are [GoEffects.no_spec].

  Takes [func] ([GoEffects.func]) which is the entry function.
  Takes [pre] ([GoEffects.args -> Memory.heap -> Prop]) which is the entry
  precondition.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current caller rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [keys] ([list string]) which are the protected local names.
  Takes [stmt] ([E.stmt]) which is the statement under proof.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [env] ([E.env]) which is the initial local environment.
  Takes [heap] ([Memory.heap]) which is the initial heap.
*)
Lemma twp_no_touch_with_entry func pre ranks level caller_meas invs meas
    keys stmt post env heap :
  no_touch_ext (GoEffects.program func) ranks level keys stmt = true ->
  Nat.ltb (GoEffectsTotal.rank_level (ranks (GoEffects.entry func))) level = false ->
  (forall env' heap',
     (forall key, In key keys -> H.lookup key env' = H.lookup key env) ->
     GoEffects.on_normal post env' heap') ->
  (forall env' heap', GoEffects.on_break post env' heap') ->
  GoEffectsTotal.twp (GoEffects.program func)
    (EntryHeap.with_entry func pre (fun _ _ _ _ => True) (fun _ => GoEffects.no_spec))
    ranks level caller_meas invs meas stmt post (fun _ _ => True) env heap.
Proof.
  intros Hnt Hentry Hnorm Hbrk.
  eapply (twp_no_touch_ext _ _ _ _ _ _ _ keys _ _ _ _ Hnt); [| exact Hnorm | exact Hbrk].
  intros callee a h Hlt.
  unfold EntryHeap.with_entry.
  destruct (String.eqb callee (GoEffects.entry func)) eqn:Heq.
  - apply String.eqb_eq in Heq.
    rewrite Heq, Hentry in Hlt.
    discriminate.
  - exact I.
Qed.

(**
  [prove_internal_key_at_vc] discharges the verification condition of an
  internal [stringKeyBytesAt] callee against [internal_key_at_spec].
*)
Ltac prove_internal_key_at_vc :=
  unfold GoEffectsExt.fn_vc_h;
  try match goal with
  | Hs : ?sp "stringKeyBytesAt" = internal_key_at_spec |- _ => rewrite Hs
  end;
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb];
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
  destruct Hpre as
    (vbuf & voff & vdat &
     so & sb & sc & ss & sp & sf &
     ro & rb & rc & rs & rp & rf &
     st & cnt & ko & strc & o16 & pos &
     Hbuffer & Hoffsets & Hdata &
     Hso & Hsb & Hsection_count & Hss & Hsp & Hsf &
     Hro & Hrb & Hrc & Hrs & Hrp & Hrf &
     Hst & Hcnt & Hko & Hstrc & Hoffsets_u16_arg & Hpos &
     Hon_b & Hon_o & Hon_d &
     Rso & Rsb & Rsc & Rss &
     Rro & Rrb & Rrc & Rrs &
     Rst & Rcnt & Rko & Rstrc &
     Vsf & Vrf & Vpos);
  repeat match goal with
  | Hlookup_first : H.lookup ?key args = Some _,
    Hlookup_second : H.lookup ?key args = Some _ |- _ =>
      rewrite Hlookup_first in Hlookup_second;
      first [ injection Hlookup_second as ->
            | injection Hlookup_second as <-
            | clear Hlookup_second ]
  end;
  open_seq;
  cbn [GoEffectsExt.wp E.eval_values E.eval_expr
       H.lookup String.eqb Ascii.eqb Bool.eqb];
  eval_call_dispatch;
  unfold GoEffectsExt.swp5;
  intros g1;
  destruct (own_owned_or_nil g1 heap vbuf Hon_b)
    as (vb' & h1 & -> & Hbuffer_owned_after_buffer &
        Hbuffer_elems_after_buffer & Hcontents_after_first_own &
        Hslots_after_first_own);
  cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
       StringOps4.assign_local H.lookup H.update
       String.eqb Ascii.eqb Bool.eqb];
  rewrite (same_shape_interface vbuf vb'
             (proj1 (proj1 Hon_b)) (proj1 (proj1 Hbuffer_owned_after_buffer)));
  cbn [orb GoEffects.on_normal];
  close_seq;
  open_seq;
  cbn [GoEffectsExt.wp E.eval_values E.eval_expr
       H.lookup String.eqb Ascii.eqb Bool.eqb];
  eval_call_dispatch;
  unfold GoEffectsExt.swp5;
  intros g2;
  destruct (own_owned_or_nil g2 h1 voff
              (owned_or_nil_contents heap h1 voff Hcontents_after_first_own Hon_o))
    as (vo' & h2 & -> & Hoffsets_owned_after_data &
        Hoffsets_elems_after_data & Hcontents_after_second_own &
        Hslots_after_second_own);
  cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
       StringOps4.assign_local H.lookup H.update
       String.eqb Ascii.eqb Bool.eqb];
  rewrite (same_shape_interface voff vo'
             (proj1 (proj1 Hon_o)) (proj1 (proj1 Hoffsets_owned_after_data)));
  cbn [orb GoEffects.on_normal];
  close_seq;
  open_seq;
  cbn [GoEffectsExt.wp E.eval_values E.eval_expr
       H.lookup String.eqb Ascii.eqb Bool.eqb];
  eval_call_dispatch;
  unfold GoEffectsExt.swp5;
  intros g3;
  destruct (own_owned_or_nil g3 h2 vdat
              (owned_or_nil_contents heap h2 vdat
                 ltac:(intro;
                       rewrite Hcontents_after_second_own,
                         Hcontents_after_first_own;
                       reflexivity) Hon_d))
    as (vd' & h3 & -> & Hdata_owned_after_third & Hdata_elems_after_third &
        Hcontents_after_third_own & Hslots_after_third_own);
  cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
       StringOps4.assign_local H.lookup H.update
       String.eqb Ascii.eqb Bool.eqb];
  rewrite (same_shape_interface vdat vd'
             (proj1 (proj1 Hon_d)) (proj1 (proj1 Hdata_owned_after_third)));
  cbn [orb GoEffects.on_normal];
  close_seq;
  assert (Hcontents_after_own_triple : forall block,
            SliceOps.contents h3 block = SliceOps.contents heap block)
    by (intro;
        rewrite Hcontents_after_third_own, Hcontents_after_second_own,
          Hcontents_after_first_own;
        reflexivity);
  assert (Hslots_after_own_triple : forall idx obj,
            nth_error heap idx = Some obj -> nth_error h3 idx = Some obj)
    by (intros idx obj Hindex;
        apply Hslots_after_third_own, Hslots_after_second_own,
          Hslots_after_first_own, Hindex);
  assert (Hbuffer_owned_after_data : owned_or_nil h3 vb')
    by (apply (owned_or_nil_contents h1 h3 vb'
                 ltac:(intro;
                       rewrite Hcontents_after_third_own,
                         Hcontents_after_second_own;
                       reflexivity) Hbuffer_owned_after_buffer));
  assert (Hoffsets_owned_after_third : owned_or_nil h3 vo')
    by (apply (owned_or_nil_contents h2 h3 vo'
                 Hcontents_after_third_own Hoffsets_owned_after_data));
  assert (Hbuffer_elems_after_data : SliceOps.elements h3 (SliceOps.hdr_raw vb') =
                   SliceOps.elements heap (SliceOps.hdr_raw vbuf))
    by (unfold SliceOps.elements in *;
        rewrite Hcontents_after_third_own, Hcontents_after_second_own;
        exact Hbuffer_elems_after_buffer);
  assert (Hoffsets_elems_after_third : SliceOps.elements h3 (SliceOps.hdr_raw vo') =
                   SliceOps.elements heap (SliceOps.hdr_raw voff))
    by (unfold SliceOps.elements in *;
        rewrite Hcontents_after_third_own, Hoffsets_elems_after_data;
        unfold SliceOps.elements;
        rewrite Hcontents_after_first_own;
        reflexivity);
  assert (Hdata_elems_after_own_triple : SliceOps.elements h3 (SliceOps.hdr_raw vd') =
                    SliceOps.elements heap (SliceOps.hdr_raw vdat))
    by (rewrite Hdata_elems_after_third;
        unfold SliceOps.elements;
        rewrite Hcontents_after_second_own, Hcontents_after_first_own;
        reflexivity);
  assert (Hlen_b : List.length (SliceOps.elements heap (SliceOps.hdr_raw vbuf)) =
                   SliceOps.len (SliceOps.hdr_raw vb'))
    by (rewrite <- Hbuffer_elems_after_data;
        apply elements_length_eq;
        exact (proj1 Hbuffer_owned_after_data));
  pose proof (proj1 (proj1 Hbuffer_owned_after_data));
  pose proof (proj1 (proj1 Hoffsets_owned_after_third));
  pose proof (proj1 (proj1 Hdata_owned_after_third));
  destruct (proj1 Hbuffer_owned_after_data) as (_ & Hle_b & Hlt_b & Hcap_b & _);
  unfold Core.int64_half in Hlt_b;
  repeat progress step_wp_basic;
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  let Hsc_rec := fresh "Hsc_rec" in
  let Hnth_rec := fresh "Hnth_rec" in
  match goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ _ _ _ _ (?hx ++ [Memory.Object ?ty ?val])%list =>
      assert (Hsc_rec : forall block,
                SliceOps.contents (hx ++ [Memory.Object ty val])%list block =
                SliceOps.contents heap block)
        by (intro; rewrite contents_snoc_record; apply Hcontents_after_own_triple);
      assert (Hnth_rec : forall idx obj,
                nth_error heap idx = Some obj ->
                nth_error (hx ++ [Memory.Object ty val])%list idx = Some obj)
        by (intros idx obj Hindex; apply nth_error_app_some, Hslots_after_own_triple, Hindex)
  end;
  let close_nil_ka :=
    repeat progress (first [ step_wp_basic | open_wp_if ]);
    lazymatch goal with
    | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HReturn _) _) _ _ _ _ =>
        apply wp_hseq_step; apply wp_hreturn_step
    | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HReturn _) _ _ _ _ =>
        apply wp_hreturn_step
    end;
    cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb
         GoEffects.ret_post GoEffects.arity GoEffects.spec_post];
    unfold H.values_match;
    cbn [andb];
    split;
    [ reflexivity
    | intros ? ? ? ? ? ? ? ? ? ? ? ? ?
        E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13;
      repeat match goal with
      | Hlookup_first : H.lookup ?key args = Some _,
        Hlookup_second : H.lookup ?key args = Some _ |- _ =>
          rewrite Hlookup_first in Hlookup_second;
          let Heq := fresh "Heq" in
          injection Hlookup_second as Heq;
          lazymatch type of Heq with
          | ?lhs = ?rhs =>
              first [ subst rhs | subst lhs | clear Heq ]
          end
      end;
      exists (Memory.InterfaceValue None);
      ssplit;
      try reflexivity;
      try apply owned_or_nil_nil;
      try exact Hsc_rec;
      try exact Hnth_rec;
      unfold string_key_at_model;
      rewrite ?Hlen_b;
      repeat match goal with
      | |- context [?x =? ?y] =>
          first
          [ rewrite (proj2 (Z.eqb_eq x y) ltac:(lia))
          | rewrite (proj2 (Z.eqb_neq x y) ltac:(lia)) ]
      | |- context [?x <? ?y] =>
          first
          [ rewrite (proj2 (Z.ltb_lt x y) ltac:(lia))
          | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) ]
      | |- context [?x <=? ?y] =>
          first
          [ rewrite (proj2 (Z.leb_le x y) ltac:(lia))
          | rewrite (proj2 (Z.leb_gt x y) ltac:(lia)) ]
      end;
      cbn;
      reflexivity ] in
  let step_le32_ka off :=
    in_seq ltac:(
      cbn [GoEffectsExt.wp E.eval_values E.eval_expr
           H.lookup String.eqb Ascii.eqb Bool.eqb];
      eval_call_dispatch;
      unfold GoEffectsExt.swp5;
      intro;
      cbn [SliceOps.eval];
      match goal with
      | |- context [((0 <=? ?a) && (?a <=? ?b) && (?b <=? ?c))%bool] =>
          replace ((0 <=? a) && (a <=? b) && (b <=? c))%bool with true
            by (symmetry; rewrite !andb_true_iff, !Z.leb_le; fast_lia)
      end;
      cbn [GoEffectsExt.w_results Nat.leb
           StringOps4.assign_results StringOps4.assign_local H.lookup H.update
           String.eqb Ascii.eqb Bool.eqb];
      norm_w;
      cbn [GoEffects.on_normal]);
    in_seq ltac:(
      cbn [GoEffectsExt.wp E.eval_values E.eval_expr
           H.lookup String.eqb Ascii.eqb Bool.eqb];
      eval_call_dispatch;
      unfold GoEffectsExt.swp5;
      intro;
      cbn [SliceOps.eval];
      rewrite (hdr_raw_value_of_reslice
                 h3 (SliceOps.hdr_raw vb') _ _ _ Hle_b Hcap_b ltac:(fast_lia));
      cbn [SliceOps.endian_size SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap];
      norm_w;
      match goal with
      | |- context [Nat.leb 4 ?l] =>
          replace (Nat.leb 4 l) with true by (symmetry; apply Nat.leb_le; fast_lia)
      end;
      unfold SliceOps.decode_endian, Words.of_Z; cbn [SliceOps.endian_word_kind
           GoEffectsExt.w_results Nat.leb StringOps4.assign_results
           StringOps4.assign_local H.lookup H.update
           String.eqb Ascii.eqb Bool.eqb];
      match goal with
      | |- context [SliceOps.decode_le SliceOps.EW32 ?bs] =>
          let Hseg := fresh "Hseg" in
          let dec := fresh "dec" in
          assert (Hseg : bs =
                    SliceOps.take_bytes 4
                      (SliceOps.segment (Z.to_nat off) 4
                         (SliceOps.elements heap (SliceOps.hdr_raw vbuf))))
            by (rewrite <- Hbuffer_elems_after_data;
                unfold SliceOps.elements;
                rewrite contents_snoc_record;
                f_equal;
                replace (Z.to_nat _ - Z.to_nat _)%nat with 4%nat by lia;
                apply segment_sub;
                lia);
          rewrite Hseg;
          let Hdec := fresh "Hdec" in
          set (dec := SliceOps.decode_le SliceOps.EW32
                        (SliceOps.take_bytes 4
                           (SliceOps.segment (Z.to_nat off) 4
                              (SliceOps.elements heap (SliceOps.hdr_raw vbuf))))) in *;
          pose proof (decode_le32_range
                        (SliceOps.take_bytes 4
                           (SliceOps.segment (Z.to_nat off) 4
                              (SliceOps.elements heap (SliceOps.hdr_raw vbuf))))) as Hdec;
          fold dec in Hdec
      end;
      norm_w;
      cbn [Memory.value_valid GoEffects.on_normal];
      norm_w;
      cbn [GoEffects.on_normal]) in
  let tail_ka row :=
    assert (Hmul_b : 0 <= row * ss <= 4294967295 * 4294967295) by nia;
    repeat progress step_wp_basic;
    open_wp_if;
    match goal with
    | |- context [if (?a <? ?b) then _ else _] => destruct (Z.ltb_spec a b)
    end;
    [ close_nil_ka |];
    repeat progress step_wp_basic;
    step_le32_ka (so + row * ss + ko);
    repeat progress step_wp_basic;
    open_seq;
    cbn [GoEffectsExt.wp E.eval_values E.eval_expr
         H.lookup String.eqb Ascii.eqb Bool.eqb];
    eval_call_dispatch;
    prep_call;
    match goal with
    | |- context [H.values_match ?vs ?ts] =>
        replace (H.values_match vs ts) with true
          by (unfold H.values_match;
              cbn [Memory.typed Memory.scalar_valid Words.typed Words.kind_eqb
                   Words.value_kind Words.value_integer andb];
              norm_w;
              rw_iface_typed_unfolded;
              reflexivity)
    end;
    try match goal with
    | Hs : ?sp "lookupSplitSlabBytes" = internal_lookup_spec |- _ => rewrite Hs
    end;
    cbn [GoEffects.ret_hyp GoEffects.arity EntryHeap.with_entry
         String.eqb Ascii.eqb Bool.eqb internal_lookup_spec
         GoEffects.spec_pre GoEffects.spec_post];
    split;
    [ eexists _, _, _, _, _;
      ssplit;
      try reflexivity;
      try lia;
      [ apply (owned_or_nil_contents h3 _ vo'
                 ltac:(intro; apply contents_snoc_record) Hoffsets_owned_after_third)
      | apply (owned_or_nil_contents h3 _ vd'
                 ltac:(intro; apply contents_snoc_record) Hdata_owned_after_third) ]
    |];
    intros rets heap' Hpost_r Hvm_r;
    destruct (Hpost_r _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl)
      as (rv & -> & Hrv_on & Hrv_lc & Hrv_el & Hrv_sc & Hrv_nth);
    cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
         StringOps4.assign_local H.lookup H.update
         String.eqb Ascii.eqb Bool.eqb];
    try rewrite (Memory.typed_value_valid _ _ (proj1 (proj1 Hrv_on)));
    cbn [GoEffects.on_normal];
    close_seq;
    lazymatch goal with
    | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HReturn _) _) _ _ _ _ =>
        apply wp_hseq_step; apply wp_hreturn_step
    | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HReturn _) _ _ _ _ =>
        apply wp_hreturn_step
    end;
    cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb
         GoEffects.ret_post GoEffects.arity GoEffects.spec_post];
    unfold H.values_match;
    cbn [andb];
    rewrite (proj1 (proj1 Hrv_on));
    split;
    [ reflexivity
    | intros ? ? ? ? ? ? ? ? ? ? ? ? ?
        E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13;
      repeat match goal with
      | Hlookup_first : H.lookup ?key args = Some _,
        Hlookup_second : H.lookup ?key args = Some _ |- _ =>
          rewrite Hlookup_first in Hlookup_second;
          let Heq := fresh "Heq" in
          injection Hlookup_second as Heq;
          lazymatch type of Heq with
          | ?lhs = ?rhs =>
              first [ subst rhs | subst lhs | clear Heq ]
          end
      end;
      exists rv;
      ssplit;
      try reflexivity;
      try exact Hrv_on;
      try exact Hrv_lc;
      [ rewrite Hrv_el;
        replace (SliceOps.elements (h3 ++ _)%list (SliceOps.hdr_raw vo'))
          with (SliceOps.elements heap (SliceOps.hdr_raw voff))
          by (unfold SliceOps.elements;
              rewrite contents_snoc_record;
              symmetry;
              exact Hoffsets_elems_after_third);
        replace (SliceOps.elements (h3 ++ _)%list (SliceOps.hdr_raw vd'))
          with (SliceOps.elements heap (SliceOps.hdr_raw vdat))
          by (unfold SliceOps.elements;
              rewrite contents_snoc_record;
              symmetry;
              exact Hdata_elems_after_own_triple);
        unfold string_key_at_model;
        rewrite ?Hlen_b;
        repeat match goal with
        | |- context [?x =? ?y] =>
            first
            [ rewrite (proj2 (Z.eqb_eq x y) ltac:(lia))
            | rewrite (proj2 (Z.eqb_neq x y) ltac:(lia)) ]
        | |- context [?x <? ?y] =>
            first
            [ rewrite (proj2 (Z.ltb_lt x y) ltac:(lia))
            | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) ]
        | |- context [?x <=? ?y] =>
            first
            [ rewrite (proj2 (Z.leb_le x y) ltac:(lia))
            | rewrite (proj2 (Z.leb_gt x y) ltac:(lia)) ]
        end;
        cbv iota;
        reflexivity
      | intros block; rewrite Hrv_sc; apply Hsc_rec
      | intros idx obj Hindex; apply Hrv_nth, Hnth_rec, Hindex ] ] in
  open_wp_if;
  destruct (Z.ltb_spec pos 0); [close_nil_ka |];
  repeat progress step_wp_basic;
  open_wp_if;
  destruct (Z.leb_spec cnt pos); [close_nil_ka |];
  repeat progress step_wp_basic;
  open_wp_if;
  destruct (Z.ltb_spec ss (ko + 4)); [close_nil_ka |];
  repeat progress step_wp_basic;
  open_wp_if;
  destruct rp;
  [ repeat progress step_wp_basic;
    open_wp_if;
    match goal with
    | |- context [if (?a <? ?b) then _ else _] => destruct (Z.ltb_spec a b)
    end;
    [ close_nil_ka |];
    repeat progress step_wp_basic;
    step_le32_ka (ro + (st + pos) * 4);
    repeat progress step_wp_basic;
    open_wp_if;
    match goal with
    | |- context [if (?ref_val =? 0) then _ else _] =>
        destruct (Z.eqb_spec ref_val 0);
        [ close_nil_ka | tail_ka (ref_val - 1) ]
    end
  | repeat progress step_wp_basic;
    open_wp_if;
    destruct (Z.ltb_spec 4294967295 (st + pos));
    [ close_nil_ka | tail_ka (st + pos) ] ].

(**
  [reg_typed_map] states that every register present in [env] and listed in
  [type_map] holds a value well-typed at its declared memory type.

  Takes [type_map] ([list (string * Memory.mem_type)]) which associates local
  register names with their expected types.
  Takes [env] ([E.env]) which is the local environment.
*)
Definition reg_typed_map
    (type_map : list (string * Memory.mem_type)) (env : E.env) : Prop :=
  forall name mem_ty,
    In (name, mem_ty) type_map ->
    match H.lookup name env with
    | None     => True
    | Some val => Memory.typed mem_ty val = true
    end.

(**
  [same_shape_of_typed] proves runtime shape equality for any two values typed
  at one of the scalar, interface, word, pointer, or [ski_type] register types.

  Takes [mem_ty] ([Memory.mem_type]) which is the shared register type.
  Takes [first_val] ([Memory.mem_value]) which is the first typed value.
  Takes [second_val] ([Memory.mem_value]) which is the second typed value.
*)
Lemma same_shape_of_typed mem_ty first_val second_val :
  (match mem_ty with
   | Memory.Scalar Core.TInt
   | Memory.Scalar Core.TBool
   | Memory.Interface
   | Memory.Word _
   | Memory.Pointer _ => True
   | _ => mem_ty = ski_type
   end) ->
  Memory.typed mem_ty first_val = true ->
  Memory.typed mem_ty second_val = true ->
  StringOps4.H.same_shape first_val second_val = true.
Proof.
  intros Hkind Htyped_first Htyped_second.
  apply (same_shape_typed_gen mem_ty first_val second_val).
  - destruct mem_ty; try (rewrite Hkind; reflexivity);
      try (destruct leaf; reflexivity); reflexivity.
  - exact Htyped_first.
  - exact Htyped_second.
Qed.

(**
  [assign_reg_typed_ok] proves that assigning a well-typed value to a tracked
  register succeeds under both [H.assign_local] and [StringOps4.assign_local]
  and preserves [reg_typed_map].

  Takes [type_map] ([list (string * Memory.mem_type)]) which maps tracked
  register names to their expected types.
  Takes [env] ([E.env]) which is the local environment before assignment.
  Takes [name] ([string]) which is the assigned register name.
  Takes [mem_ty] ([Memory.mem_type]) which is the register's declared type.
  Takes [val] ([Memory.mem_value]) which is the value being assigned.
*)
Lemma assign_reg_typed_ok type_map env name mem_ty val :
  NoDup (map fst type_map) ->
  reg_typed_map type_map env ->
  In (name, mem_ty) type_map ->
  (match mem_ty with
   | Memory.Scalar Core.TInt
   | Memory.Scalar Core.TBool
   | Memory.Interface
   | Memory.Word _
   | Memory.Pointer _ => True
   | _ => mem_ty = ski_type
   end) ->
  Memory.typed mem_ty val = true ->
  H.assign_local name val env = Some (H.update name val env) /\
  StringOps4.assign_local name val env = Some (H.update name val env) /\
  reg_typed_map type_map (H.update name val env).
Proof.
  intros Hnodup Hok Hin Hkind Hval.
  pose proof (Hok name mem_ty Hin) as Hlookup.
  assert (Hassign : H.assign_local name val env = Some (H.update name val env)).
  {
    unfold H.assign_local.
    destruct (H.lookup name env) as [old_val |].
    - rewrite (same_shape_of_typed mem_ty old_val val Hkind Hlookup Hval).
      reflexivity.
    - reflexivity.
  }
  repeat split.
  - exact Hassign.
  - exact (StringOps4.assign_local_extends _ _ _ _ Hassign).
  - intros other_name other_ty Hother.
    rewrite GoEffects.lookup_update.
    destruct (String.eqb_spec other_name name) as [-> | Hneq].
    + assert (Heq_ty : other_ty = mem_ty).
      {
        clear -Hnodup Hin Hother.
        induction type_map as [| [key key_ty] rest IH].
        - contradiction.
        - cbn in Hnodup.
          inversion Hnodup as [| ? ? Hnot_in Hnodup'].
          subst.
          destruct Hin as [E1 | Hin], Hother as [E2 | Hother].
          + injection E1 as ? ?.
            injection E2 as ? ?.
            congruence.
          + injection E1 as -> <-.
            exfalso.
            apply Hnot_in.
            exact (in_map fst _ _ Hother).
          + injection E2 as -> <-.
            exfalso.
            apply Hnot_in.
            exact (in_map fst _ _ Hin).
          + exact (IH Hnodup' Hin Hother).
      }
      subst other_ty.
      exact Hval.
    + exact (Hok other_name other_ty Hother).
Qed.

(**
  [string_key_bytes_at_fn] records the exported [E.function] definition of
  [stringKeyBytesAt] shared across all binary-search subjects.
*)
Definition string_key_bytes_at_fn : E.function :=
  {|
    E.signature_id := "stringKeyBytesAt";
    E.captures := [];
    E.parameters := [
      ("index.Buffer", Memory.Interface);
      ("index.StringOffsets", Memory.Interface);
      ("index.StringData", Memory.Interface);
      ("index.Section.Offset", Memory.Word Words.Uint32);
      ("index.Section.ByteLength", Memory.Word Words.Uint32);
      ("index.Section.Count", Memory.Word Words.Uint32);
      ("index.Section.Stride", Memory.Word Words.Uint32);
      ("index.Section.Present", Memory.Scalar Core.TBool);
      ("index.Section.Flags", Memory.Scalar Core.TInt);
      ("index.RefVector.Offset", Memory.Word Words.Uint32);
      ("index.RefVector.ByteLength", Memory.Word Words.Uint32);
      ("index.RefVector.Count", Memory.Word Words.Uint32);
      ("index.RefVector.Stride", Memory.Word Words.Uint32);
      ("index.RefVector.Present", Memory.Scalar Core.TBool);
      ("index.RefVector.Flags", Memory.Scalar Core.TInt);
      ("index.Start", Memory.Word Words.Uint32);
      ("index.Count", Memory.Word Words.Uint32);
      ("index.KeyOffset", Memory.Word Words.Uint32);
      ("index.StringCount", Memory.Word Words.Uint32);
      ("index.Offsets16", Memory.Scalar Core.TBool);
      ("position", Memory.Scalar Core.TInt)
    ];
    E.function_results := [Memory.Interface];
    E.result_slots := [None];
    E.body := E.HSeq
      (E.HSeq
        (E.HCall ["index.Buffer"] "#slice.own" [E.ERegister "index.Buffer"])
        (E.HSeq
          (E.HCall ["index.StringOffsets"] "#slice.own" [E.ERegister "index.StringOffsets"])
          (E.HCall ["index.StringData"] "#slice.own" [E.ERegister "index.StringData"])))
      (E.HSeq
        (E.HSeq
          (E.HAllocate "index" "StringKeyIndex")
          (E.HSeq
            (E.HStore
              (E.PField (E.PRoot (E.ERegister "index")) "Buffer")
              (E.ERegister "index.Buffer"))
            (E.HSeq
              (E.HStore
                (E.PField (E.PRoot (E.ERegister "index")) "StringOffsets")
                (E.ERegister "index.StringOffsets"))
              (E.HSeq
                (E.HStore
                  (E.PField (E.PRoot (E.ERegister "index")) "StringData")
                  (E.ERegister "index.StringData"))
                (E.HSeq
                  (E.HStore
                    (E.PField (E.PField (E.PRoot (E.ERegister "index")) "Section") "Offset")
                    (E.ERegister "index.Section.Offset"))
                  (E.HSeq
                    (E.HStore
                      (E.PField
                        (E.PField (E.PRoot (E.ERegister "index")) "Section")
                        "ByteLength")
                      (E.ERegister "index.Section.ByteLength"))
                    (E.HSeq
                      (E.HStore
                        (E.PField (E.PField (E.PRoot (E.ERegister "index")) "Section") "Count")
                        (E.ERegister "index.Section.Count"))
                      (E.HSeq
                        (E.HStore
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "Section")
                          "Stride")
                          (E.ERegister "index.Section.Stride"))
                        (E.HSeq
                          (E.HStore
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "Section")
                          "Present")
                          (E.ERegister "index.Section.Present"))
                          (E.HSeq
                          (E.HStore
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "Section")
                          "Flags")
                          (E.ERegister "index.Section.Flags"))
                          (E.HSeq
                          (E.HStore
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "RefVector")
                          "Offset")
                          (E.ERegister "index.RefVector.Offset"))
                          (E.HSeq
                          (E.HStore
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "RefVector")
                          "ByteLength")
                          (E.ERegister "index.RefVector.ByteLength"))
                          (E.HSeq
                          (E.HStore
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "RefVector")
                          "Count")
                          (E.ERegister "index.RefVector.Count"))
                          (E.HSeq
                          (E.HStore
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "RefVector")
                          "Stride")
                          (E.ERegister "index.RefVector.Stride"))
                          (E.HSeq
                          (E.HStore
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "RefVector")
                          "Present")
                          (E.ERegister "index.RefVector.Present"))
                          (E.HSeq
                          (E.HStore
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "RefVector")
                          "Flags")
                          (E.ERegister "index.RefVector.Flags"))
                          (E.HSeq
                          (E.HStore
                          (E.PField (E.PRoot (E.ERegister "index")) "Start")
                          (E.ERegister "index.Start"))
                          (E.HSeq
                          (E.HStore
                          (E.PField (E.PRoot (E.ERegister "index")) "Count")
                          (E.ERegister "index.Count"))
                          (E.HSeq
                          (E.HStore
                          (E.PField (E.PRoot (E.ERegister "index")) "KeyOffset")
                          (E.ERegister "index.KeyOffset"))
                          (E.HSeq
                          (E.HStore
                          (E.PField (E.PRoot (E.ERegister "index")) "StringCount")
                          (E.ERegister "index.StringCount"))
                          (E.HStore
                          (E.PField (E.PRoot (E.ERegister "index")) "Offsets16")
                          (E.ERegister "index.Offsets16"))))))))))))))))))))))
        (E.HSeq
          (E.HSeq
            (E.HSeq
              (E.HSeq
                (E.HAssign
                  "#t4"
                  (E.EBinary
                    Core.BLt
                    (E.ERegister "position")
                    (E.EValue (Memory.Leaf (Core.VInt 0%Z)))))
                (E.HIf
                  (E.ERegister "#t4")
                  E.HSkip
                  (E.HSeq
                    (E.HSeq
                      (E.HSeq
                        (E.HNumeric
                          "#t0"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "position"])
                        (E.HSeq
                          (E.HLoad "#t1" (E.PField (E.PRoot (E.ERegister "index")) "Count"))
                          (E.HNumeric
                          "#t2"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t1"])))
                      (E.HNumeric
                        "#t3"
                        (Numeric.Compare Operations.Le)
                        [E.ERegister "#t2"; E.ERegister "#t0"]))
                    (E.HAssign "#t4" (E.ERegister "#t3")))))
              (E.HSeq
                (E.HAssign "#t11" (E.ERegister "#t4"))
                (E.HIf
                  (E.ERegister "#t11")
                  E.HSkip
                  (E.HSeq
                    (E.HSeq
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HLoad
                          "#t5"
                          (E.PField (E.PRoot (E.ERegister "index")) "KeyOffset"))
                          (E.HNumeric
                          "#t6"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t5"]))
                          (E.HNumeric
                          "#t7"
                          (Numeric.Binary Operations.Add)
                          [
                          E.ERegister "#t6";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4%Z))
                          ]))
                        (E.HSeq
                          (E.HLoad
                          "#t8"
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "Section")
                          "Stride"))
                          (E.HNumeric
                          "#t9"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t8"])))
                      (E.HNumeric
                        "#t10"
                        (Numeric.Compare Operations.Lt)
                        [E.ERegister "#t9"; E.ERegister "#t7"]))
                    (E.HAssign "#t11" (E.ERegister "#t10"))))))
            (E.HIf
              (E.ERegister "#t11")
              (E.HReturn [E.EValue (Memory.InterfaceValue None)])
              E.HSkip))
          (E.HSeq
            (E.HSeq
              (E.HNumeric
                "#t12"
                (Numeric.Convert (Numeric.Word32 Words.Uint64))
                [E.ERegister "position"])
              (E.HAssign "positionU64" (E.ERegister "#t12")))
            (E.HSeq
              (E.HAssign
                "recordRow"
                (E.EValue (Memory.WordValue (Words.Word Words.Uint64 0%Z))))
              (E.HSeq
                (E.HSeq
                  (E.HLoad
                    "#t13"
                    (E.PField
                       (E.PField (E.PRoot (E.ERegister "index")) "RefVector")
                       "Present"))
                  (E.HIf
                    (E.ERegister "#t13")
                    (E.HSeq
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad
                          "#t14"
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "RefVector")
                          "Offset"))
                          (E.HNumeric
                          "#t15"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t14"]))
                          (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad "#t16" (E.PField (E.PRoot (E.ERegister "index")) "Start"))
                          (E.HNumeric
                          "#t17"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t16"]))
                          (E.HNumeric
                          "#t18"
                          (Numeric.Binary Operations.Add)
                          [E.ERegister "#t17"; E.ERegister "positionU64"]))
                          (E.HNumeric
                          "#t19"
                          (Numeric.Binary Operations.Mul)
                          [
                          E.ERegister "#t18";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4%Z))
                          ])))
                          (E.HNumeric
                          "#t20"
                          (Numeric.Binary Operations.Add)
                          [E.ERegister "#t15"; E.ERegister "#t19"]))
                        (E.HAssign "refOffset" (E.ERegister "#t20")))
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HNumeric
                          "#t21"
                          (Numeric.Binary Operations.Add)
                          [
                          E.ERegister "refOffset";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4%Z))
                          ])
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad "#t22" (E.PField (E.PRoot (E.ERegister "index")) "Buffer"))
                          (E.HCall ["#t23"] "#slice.len" [E.ERegister "#t22"]))
                          (E.HNumeric
                          "#t24"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t23"])))
                          (E.HNumeric
                          "#t25"
                          (Numeric.Compare Operations.Lt)
                          [E.ERegister "#t24"; E.ERegister "#t21"]))
                          (E.HIf
                          (E.ERegister "#t25")
                          (E.HReturn [E.EValue (Memory.InterfaceValue None)])
                          E.HSkip))
                        (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad "#t26" (E.PField (E.PRoot (E.ERegister "index")) "Buffer"))
                          (E.HAssign "#t27" (E.ERegister "#t26")))
                          (E.HSeq
                          (E.HNumeric
                          "#t28"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "refOffset"])
                          (E.HSeq
                          (E.HNumeric
                          "#t29"
                          (Numeric.Binary Operations.Add)
                          [
                          E.ERegister "refOffset";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4%Z))
                          ])
                          (E.HNumeric
                          "#t30"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "#t29"]))))
                          (E.HCall
                          ["#t31"]
                          "#slice.slice"
                          [E.ERegister "#t27"; E.ERegister "#t28"; E.ERegister "#t30"]))
                          (E.HCall ["#t32"] "#slice.get_le32" [E.ERegister "#t31"]))
                          (E.HAssign "ref" (E.ERegister "#t32")))
                          (E.HSeq
                          (E.HSeq
                          (E.HNumeric
                          "#t33"
                          (Numeric.Compare Operations.Eq)
                          [
                          E.ERegister "ref";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint32 0%Z))
                          ])
                          (E.HIf
                          (E.ERegister "#t33")
                          (E.HReturn [E.EValue (Memory.InterfaceValue None)])
                          E.HSkip))
                          (E.HSeq
                          (E.HSeq
                          (E.HNumeric
                          "#t34"
                          (Numeric.Binary Operations.Sub)
                          [
                          E.ERegister "ref";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint32 1%Z))
                          ])
                          (E.HNumeric
                          "#t35"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t34"]))
                          (E.HAssign "recordRow" (E.ERegister "#t35")))))))
                    (E.HSeq
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HLoad "#t36" (E.PField (E.PRoot (E.ERegister "index")) "Start"))
                          (E.HNumeric
                          "#t37"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t36"]))
                          (E.HNumeric
                          "#t38"
                          (Numeric.Binary Operations.Add)
                          [E.ERegister "#t37"; E.ERegister "positionU64"]))
                        (E.HAssign "recordRow" (E.ERegister "#t38")))
                      (E.HSeq
                        (E.HNumeric
                          "#t39"
                          (Numeric.Compare Operations.Lt)
                          [
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4294967295%Z));
                          E.ERegister "recordRow"
                          ])
                        (E.HIf
                          (E.ERegister "#t39")
                          (E.HReturn [E.EValue (Memory.InterfaceValue None)])
                          E.HSkip)))))
                (E.HSeq
                  (E.HSeq
                    (E.HSeq
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad
                          "#t40"
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "Section")
                          "Offset"))
                          (E.HNumeric
                          "#t41"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t40"]))
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad
                          "#t42"
                          (E.PField
                          (E.PField (E.PRoot (E.ERegister "index")) "Section")
                          "Stride"))
                          (E.HNumeric
                          "#t43"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t42"]))
                          (E.HNumeric
                          "#t44"
                          (Numeric.Binary Operations.Mul)
                          [E.ERegister "recordRow"; E.ERegister "#t43"])))
                          (E.HNumeric
                          "#t45"
                          (Numeric.Binary Operations.Add)
                          [E.ERegister "#t41"; E.ERegister "#t44"]))
                        (E.HSeq
                          (E.HLoad
                          "#t46"
                          (E.PField (E.PRoot (E.ERegister "index")) "KeyOffset"))
                          (E.HNumeric
                          "#t47"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t46"])))
                      (E.HNumeric
                        "#t48"
                        (Numeric.Binary Operations.Add)
                        [E.ERegister "#t45"; E.ERegister "#t47"]))
                    (E.HAssign "keyOffset" (E.ERegister "#t48")))
                  (E.HSeq
                    (E.HSeq
                      (E.HSeq
                        (E.HSeq
                          (E.HNumeric
                          "#t49"
                          (Numeric.Binary Operations.Add)
                          [
                          E.ERegister "keyOffset";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4%Z))
                          ])
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad "#t50" (E.PField (E.PRoot (E.ERegister "index")) "Buffer"))
                          (E.HCall ["#t51"] "#slice.len" [E.ERegister "#t50"]))
                          (E.HNumeric
                          "#t52"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t51"])))
                        (E.HNumeric
                          "#t53"
                          (Numeric.Compare Operations.Lt)
                          [E.ERegister "#t52"; E.ERegister "#t49"]))
                      (E.HIf
                        (E.ERegister "#t53")
                        (E.HReturn [E.EValue (Memory.InterfaceValue None)])
                        E.HSkip))
                    (E.HSeq
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad "#t54" (E.PField (E.PRoot (E.ERegister "index")) "Buffer"))
                          (E.HAssign "#t55" (E.ERegister "#t54")))
                          (E.HSeq
                          (E.HNumeric
                          "#t56"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "keyOffset"])
                          (E.HSeq
                          (E.HNumeric
                          "#t57"
                          (Numeric.Binary Operations.Add)
                          [
                          E.ERegister "keyOffset";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4%Z))
                          ])
                          (E.HNumeric
                          "#t58"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "#t57"]))))
                          (E.HCall
                          ["#t59"]
                          "#slice.slice"
                          [E.ERegister "#t55"; E.ERegister "#t56"; E.ERegister "#t58"]))
                          (E.HCall ["#t60"] "#slice.get_le32" [E.ERegister "#t59"]))
                        (E.HAssign "reference" (E.ERegister "#t60")))
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HLoad
                          "#t62"
                          (E.PField (E.PRoot (E.ERegister "index")) "StringOffsets"))
                          (E.HAssign "#t63" (E.ERegister "#t62")))
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad
                          "#t64"
                          (E.PField (E.PRoot (E.ERegister "index")) "StringData"))
                          (E.HAssign "#t65" (E.ERegister "#t64")))
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad
                          "#t66"
                          (E.PField (E.PRoot (E.ERegister "index")) "StringCount"))
                          (E.HAssign "#t67" (E.ERegister "#t66")))
                          (E.HSeq
                          (E.HSeq
                          (E.HLoad
                          "#t68"
                          (E.PField (E.PRoot (E.ERegister "index")) "Offsets16"))
                          (E.HAssign "#t69" (E.ERegister "#t68")))
                          (E.HCall
                          ["#t61"]
                          "lookupSplitSlabBytes"
                          [
                          E.ERegister "#t63";
                          E.ERegister "#t65";
                          E.ERegister "#t67";
                          E.ERegister "reference";
                          E.ERegister "#t69"
                          ])))))
                        (E.HReturn [E.ERegister "#t61"]))))))))))
  |}.

(**
  [internal_key_at_vc_generic] proves the verification condition of
  [string_key_bytes_at_fn] once for any program exporting [string_key_bytes_at_fn]
  and [lookup_split_slab_bytes_fn] with standard slice intrinsics.

  Takes [prog] ([E.program]) which is the enclosing exported program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [invs] ([string -> E.env -> Memory.heap -> GoEffects.invariants]) which
  supplies loop invariants.
*)
Lemma internal_key_at_vc_generic
    (prog : E.program) (specs : string -> GoEffects.spec) invs :
  E.types prog = [("StringKeyIndex", ski_type)] ->
  H.lookup "stringKeyBytesAt" (E.functions prog) = Some string_key_bytes_at_fn ->
  E.function_metadata_valid prog string_key_bytes_at_fn = true ->
  H.lookup "lookupSplitSlabBytes" (E.functions prog) = Some lookup_split_slab_bytes_fn ->
  E.function_metadata_valid prog lookup_split_slab_bytes_fn = true ->
  SliceOps.slice_call prog "#slice.own" = Some SliceOps.Own ->
  SliceOps.slice_call prog "#slice.len" = Some SliceOps.Len ->
  SliceOps.slice_call prog "#slice.slice" = Some SliceOps.Slice ->
  SliceOps.slice_call prog "#slice.get_le32" = Some (SliceOps.GetEndian false SliceOps.EW32) ->
  SliceOps.slice_call prog "lookupSplitSlabBytes" = None ->
  StringOps3.string_call prog "lookupSplitSlabBytes" = None ->
  StringOps2.string_call prog "lookupSplitSlabBytes" = None ->
  StringOps.string_call prog "lookupSplitSlabBytes" = None ->
  specs "stringKeyBytesAt" = internal_key_at_spec ->
  specs "lookupSplitSlabBytes" = internal_lookup_spec ->
  GoEffectsExt.fn_vc_h prog specs False true 5 invs
    "stringKeyBytesAt" string_key_bytes_at_fn.
Proof.
  intros Hprog_types Hfn_ka Hmeta_ka Hfn_lk Hmeta_lk
         Hsc_own Hsc_len Hsc_slice Hslice_get_le_word
         Hsc_lk Hlookup_not_string_arith Hlookup_not_string_ext
         Hlookup_not_string_base Hspec_ka Hspec_lk.
  unfold ski_type, ski_section_type in Hprog_types.
  unfold string_key_bytes_at_fn in Hfn_ka, Hmeta_ka |- *.
  unfold lookup_split_slab_bytes_fn in Hfn_lk, Hmeta_lk.
  prove_internal_key_at_vc.
Qed.

(**
  [solve_internal_key_at_vc] discharges the verification condition of an
  internal [stringKeyBytesAt] callee by instantiating
  [internal_key_at_vc_generic].
*)
Ltac solve_internal_key_at_vc :=
  apply internal_key_at_vc_generic;
  [ ..
  | unfold EntryHeap.with_entry;
    cbn [GoEffects.entry GoSlices.mk_func String.eqb Ascii.eqb Bool.eqb];
    reflexivity
  | unfold EntryHeap.with_entry;
    cbn [GoEffects.entry GoSlices.mk_func String.eqb Ascii.eqb Bool.eqb];
    reflexivity ];
  vm_compute; reflexivity.
