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
From RocqHopper.Spec Require Import RSE.
From RocqHopper.RH Require Import ApiV2Slices.
From RocqHopper.Profiles.Go Require Import GoEffectsTotal.
From RH.Subjects.proofs.deltaDecodeBytesGo Require Import deltaDecodeBytesGo_contract_subject.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [delta_decode_loop_inv] preserves the slice header validity, element byte bounds,
  local register types, and forward cursor bounds across every iteration of
  [deltaDecodeBytesGo].

  Takes [current_env] ([E.env]) which holds the current local registers.
  Takes [current_heap] ([Memory.heap]) which holds the current heap state.
*)
Local Definition delta_decode_loop_inv (current_env : E.env)
    (current_heap : Memory.heap) : Prop :=
  GoEffects.typed_local current_env "data" Memory.Interface /\
  GoEffects.typed_local current_env "index" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "#t0" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "#t1" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "#t2" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "#t3" (Memory.Scalar Core.TInt) /\
  GoEffects.typed_local current_env "#t4" (Memory.Scalar Core.TInt) /\
  Sem.slice_reg current_heap current_env "data" /\
  Sem.slice_in current_heap current_env "data" 0 256 /\
  1 <= Sem.local_int current_env "index" /\
  ((RSE.length (Sem.local_hseq current_heap current_env "data") = 0 /\
    Sem.local_int current_env "index" = 1) \/
   Sem.local_int current_env "index" <=
     RSE.length (Sem.local_hseq current_heap current_env "data")).

Local Hint Unfold delta_decode_loop_inv : rh_unfold.

(**
  [delta_decode_invariants] attaches [delta_decode_loop_inv] to loop 0 of
  [deltaDecodeBytesGo].

  Takes [function_name] ([string]) which names the target function.
  Takes [entry_env] ([E.env]) which holds the entry parameter bindings.
*)
Local Definition delta_decode_invariants (function_name : string)
    (entry_env : E.env) : GoEffects.invariants :=
  if String.eqb function_name "deltaDecodeBytesGo" then
    [(Sem.loop_of body "deltaDecodeBytesGo" 0, delta_decode_loop_inv)]
  else
    [].

(**
  [delta_decode_measures] defines the strictly decreasing forward cursor variant
  [len(data) - index + 1] for [deltaDecodeBytesGo].

  Takes [function_name] ([string]) which names the target function.
  Takes [entry_env] ([E.env]) which holds the entry parameter bindings.
*)
Local Definition delta_decode_measures (function_name : string)
    (entry_env : E.env) : GoEffectsTotal.measures :=
  if String.eqb function_name "deltaDecodeBytesGo" then
    [(Sem.loop_of body "deltaDecodeBytesGo" 0,
      fun current_env current_heap =>
        RSE.length (Sem.local_hseq current_heap current_env "data") -
          Sem.local_int current_env "index" + 1)]
  else
    [].

(**
  [delta_decode_ranks] assigns a flat call rank to [deltaDecodeBytesGo].

  Takes [function_name] ([string]) which names the target function.
*)
Local Definition delta_decode_ranks (function_name : string)
    : GoEffectsTotal.rank :=
  if String.eqb function_name "deltaDecodeBytesGo" then
    GoEffectsTotal.Rank 1 (fun _ _ => 0)
  else
    GoEffectsTotal.no_rank.

(**
  [close_delta_decode_vcs] closes the residual arithmetic and typing subgoals for
  [deltaDecodeBytesGo].
*)
Local Ltac close_delta_decode_vcs :=
  unfold delta_decode_loop_inv, GoEffects.typed_local in *;
  repeat match goal with
  | |- _ /\ _ => split
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  end;
  cbn [H.lookup String.eqb Ascii.eqb Bool.eqb Memory.typed Memory.scalar_valid] in *;
  repeat match goal with
  | _ : context [?x mod 256] |- _ =>
      match goal with
      | _ : 0 <= x mod 256 < 256 |- _ => fail 1
      | _ => pose proof (Z.mod_pos_bound x 256 ltac:(lia))
      end
  | |- context [?x mod 256] =>
      match goal with
      | _ : 0 <= x mod 256 < 256 |- _ => fail 1
      | _ => pose proof (Z.mod_pos_bound x 256 ltac:(lia))
      end
  end;
  repeat match goal with
  | |- context [Core.normalize64 ?x] =>
      rewrite (Core.normalize64_identity x)
        by (unfold Core.signed64, Core.int64_half in *; lia)
  | H : context [Core.normalize64 ?x] |- _ =>
      rewrite (Core.normalize64_identity x) in H
        by (unfold Core.signed64, Core.int64_half in *; lia)
  end;
  unfold Core.int64_half in *;
  rewrite ?SliceOps.length_upd in *;
  try (apply SliceOps.ints_ok_upd; [unfold Core.int64_half in *; lia | assumption]);
  try (apply SliceOps.elems_in_upd; [lia | assumption]);
  try (apply Bool.andb_true_iff;
       split; [apply Z.leb_le | apply Z.ltb_lt];
       lia);
  try reflexivity;
  try assumption;
  try lia;
  try (left; split; lia);
  try (right; lia);
  try (exfalso; lia).

(**
  [delta_decode_safe] proves panic-freedom and progress of [deltaDecodeBytesGo] in a
  single strict verification-condition pass.
*)
Local Lemma delta_decode_safe : goal_0 /\ nostuck_goal.
Proof.
  unfold goal_0, nostuck_goal, Sem.never_stuck.
  match goal with
  | |- EntryHeap.never_panics ?fn ?pre /\ EntryHeap.never_stuck ?fn ?pre =>
      assert (Hvc :
        GoEffectsExt.program_vc_h (GoEffects.program fn)
          (EntryHeap.with_entry fn pre (fun _ _ _ _ => True) rh_specs)
          False true 5 (GoEffects.lift_invs delta_decode_invariants)
          (E.functions (GoEffects.program fn)))
  end.
  - rh_slices_vc_step.
    all: close_delta_decode_vcs.
  - split.
    + exact (EntryHeap.nopanic_of_vc body _ rh_specs _ true Hvc).
    + exact (EntryHeap.nostuck_of_vc body _ _ False rh_specs _
        ltac:(vm_compute; reflexivity) Hvc).
Qed.

(**
  [deltaDecodeBytesGo_contract] proves panic-freedom and termination of
  [deltaDecodeBytesGo].
*)
Theorem deltaDecodeBytesGo_contract : subject_goal.
Proof.
  unfold subject_goal.
  split.
  - exact (proj1 delta_decode_safe).
  - unfold goal_1.
    apply (GoEffectsTotal.terminates_from_heap_of_tvc body _ rh_specs
      delta_decode_invariants delta_decode_measures delta_decode_ranks).
    unfold EntryHeap.with_entry in *.
    cbn -[Core.normalize64 Words.normalize Z.shiftl Z.shiftr
          Z.land Z.lor Z.lxor Z.ldiff Z.lnot].
    unfold GoEffectsTotal.tfn_vc, GoEffectsTotal.rank_lt,
      GoControlTotal.GoControlTotal.rank_lt in *.
    autounfold with rh_unfold in *.
    repeat (rh_fx_step_lean_with rh_fx_slices).
    rh_entry_slice.
    rh_slice_bounds.
    rh_subject_vc_clean.
    all: close_delta_decode_vcs.
Qed.

(**
  [deltaDecodeBytesGo_contract_nostuck] proves progress for [deltaDecodeBytesGo].
*)
Theorem deltaDecodeBytesGo_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 delta_decode_safe).
Qed.
