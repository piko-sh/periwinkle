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
From Proofs.proofs.lib Require Import EntryHeapAll WireStep.
From RH.Subjects.proofs.wire.pushDAGChildCheck Require Import
  pushDAGChildCheck_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [pushDAG_post] states that [pushDAGChildCheck] rejects out-of-range node identifiers
  and only requests a DFS push when [id] is in bounds and unvisited.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [results] ([list Memory.mem_value]) which holds [push] and [err].
*)
Local Definition pushDAG_post
    (args : E.env)
    (results : list Memory.mem_value) : Prop :=
  ((RSE.wrap_u 64%Z (Sem.int args "id") >=
    RSE.wrap_u 64%Z (RSE.length (Sem.seq args "visitState"))%Z)%Z ->
   ~ Sem.result_bool_at 0 results = true /\ Sem.result_int_at 1 results <> 0%Z) /\
  (Sem.result_int_at 1 results = 0%Z /\ Sem.result_bool_at 0 results = true ->
   (RSE.wrap_u 64%Z (Sem.int args "id") <
    RSE.wrap_u 64%Z (RSE.length (Sem.seq args "visitState"))%Z)%Z /\
   (0 <= Sem.int args "id" < RSE.length (Sem.seq args "visitState"))%Z /\
   (RSE.index (Sem.seq args "visitState") (Sem.int args "id") = 0)%Z).

(**
  [pushDAGChildCheck_contract] establishes the full contract for
  [wire.pushDAGChildCheck], including panic-freedom.
*)
Theorem pushDAGChildCheck_contract : subject_goal.
Proof.
  unfold subject_goal, goal_0, goal_1, goal_2.
  assert (Hall :
    Triple.holds Sem.returns body (fun _ => True) pushDAG_post /\
    Sem.never_panics body (fun _ => True) /\
    Sem.never_stuck body (fun _ => True)).
  { eapply (x3_all_of_vc body (fun _ => True) pushDAG_post rh_specs rh_invariants).
    - exact body_wf.
    - unfold GoEffectsExt.program_vc, body, GoStrings3.mk_func.
      cbn [GoEffects.program exported_program E.functions].
      split; [| exact I].
      rh_open_entry_fn0 body exported_entry.
      repeat (rh_fx_step_lean_with rh_fx_strings3; try lia).
      all: try (exfalso;
                rh_bool_full;
                unfold Core.signed64, Core.int64_half, Words.uint32_modulus,
                       Words.uint64_modulus in *;
                rewrite ?rh_normalize_uint64_id, ?Core.normalize64_identity in *
                  by (unfold Core.signed64, Core.int64_half; lia);
                lia).
      all: unfold pushDAG_post;
        unfold GoStrings3.seq, GoStrings3.seq_of in *;
        change (@Machine.lookup) with (@EntryHeap.H.lookup) in *;
        rh_unfold_sem;
        rh_bool_full;
        unfold StringOps.bytes, RSE.of_list, RSE.index, RSE.length in *;
        cbn [RSE.elems] in *;
        unfold Core.int64_half in *;
        rewrite ?length_map, ?StringOps.length_list_ascii in *;
        rewrite ?Core.normalize64_identity in *
          by (unfold Core.signed64, Core.int64_half; lia);
        rewrite ?rh_wrap_u64_id, ?rh_normalize_uint64_id in * by lia;
        split;
        [ intros Hge;
          split;
          [ intros Htrue; try discriminate Htrue; rh_bool_full; lia
          | try lia ]
        | intros [Herr Hpush];
          first
          [ discriminate Hpush
          | rh_bool_full;
            first
            [ lia
            | split;
              [ lia
              | split; [lia |]; destruct ((0 <=? _) && (_ <? _))%bool;
                [ assumption | reflexivity ] ] ] ] ]. }
  destruct Hall as (Hholds & Hnopanic & _).
  split; [| split].
  - intros args results Hpre Hrun.
    destruct (Z_ge_dec (wrap_u 64 (Sem.int args "id"))
      (wrap_u 64 (RSE.length (Sem.seq args "visitState")))) as [Hge | Hlt].
    + right. split; [exact Hge |].
      exact (proj1 (Hholds args results Hpre Hrun) Hge).
    + left. exact Hlt.
  - intros args results Hpre Hrun.
    destruct (Z.eq_dec (Sem.result_int_at 1 results) 0) as [Herr | Herr].
    + destruct (Sem.result_bool_at 0 results) eqn:Hpush.
      * right. split; [auto |].
        exact (proj2 (Hholds args results Hpre Hrun) (conj Herr Hpush)).
      * left. right. split; [assumption | discriminate].
    + left. left. exact Herr.
  - exact Hnopanic.
Qed.

(**
  [pushDAGChildCheck_contract_nostuck] establishes progress for
  [wire.pushDAGChildCheck].
*)
Theorem pushDAGChildCheck_contract_nostuck : nostuck_goal.
Proof.
  eapply (proj2 (proj2 (x3_all_of_vc body (fun _ => True)
            (fun _ _ => True) rh_specs rh_invariants body_wf _))).
  Unshelve.
  unfold GoEffectsExt.program_vc, body, GoStrings3.mk_func.
  cbn [GoEffects.program exported_program E.functions].
  split; [| exact I].
  rh_open_entry_fn0 body exported_entry.
  repeat (rh_fx_step_lean_with rh_fx_strings3; try lia).
  all: try (exfalso;
            rh_bool_full;
            unfold Core.signed64, Core.int64_half, Words.uint32_modulus,
                   Words.uint64_modulus in *;
            rewrite ?rh_normalize_uint64_id, ?Core.normalize64_identity in *
              by (unfold Core.signed64, Core.int64_half; lia);
            lia).
  all: exact I.
Qed.
