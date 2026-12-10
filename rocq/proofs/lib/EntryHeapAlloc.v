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
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll EntryHeapStep.
Import ListNotations.
Open Scope Z_scope.

(**
  [wp_hallocate_single] steps a single [E.HAllocate] instruction by appending a
  zero-initialised object to the heap and binding its pointer to [target_name].

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level.
  Takes [loop_invs] which supplies loop invariants.
  Takes [target_name] which is the local register receiving the pointer.
  Takes [type_id] which identifies the allocated type descriptor.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [descriptor] which is the looked-up type descriptor.
  Takes [next_locals] which is the updated local environment.
*)
Lemma wp_hallocate_single
  program specs panic_prop strict level loop_invs
  target_name type_id normal_post return_post
  locals heap descriptor next_locals :
  H.lookup type_id (E.types program) = Some descriptor ->
  H.assign_local target_name
    (Memory.PointerValue type_id (Memory.Addr (S (List.length heap)) []))
    locals = Some next_locals ->
  GoEffects.on_normal normal_post next_locals
    (heap ++ [Memory.Object descriptor (Memory.zero descriptor)])%list ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    (E.HAllocate target_name type_id) normal_post return_post locals heap.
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
  [wp_hstore_single] steps a single [E.HStore] instruction by evaluating [rhs],
  resolving [place], and storing the value into the heap.

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level.
  Takes [loop_invs] which supplies loop invariants.
  Takes [place] which is the destination memory place.
  Takes [rhs] which is the stored expression.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [value] which is the evaluated stored value.
  Takes [addr] which is the resolved heap address.
  Takes [next_heap] which is the updated heap.
*)
Lemma wp_hstore_single
  program specs panic_prop strict level loop_invs
  place rhs normal_post return_post
  locals heap value addr next_heap :
  H.eval_expr (E.lower_expr program locals rhs) locals = Some value ->
  H.resolve_place (E.heap_program program) heap locals
    (E.lower_place program locals place) = H.Address addr ->
  Memory.store heap addr value = Memory.Ok next_heap ->
  GoEffects.on_normal normal_post locals next_heap ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    (E.HStore place rhs) normal_post return_post locals heap.
Proof.
  intros Heval Hplace Hstore Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffects.prim, H.execute, H.with_place.
  rewrite Heval, Hplace, Hstore.
  exact Hpost.
Qed.

(**
  [wp_hload_single] steps a single [E.HLoad] instruction at level 4 or above by
  resolving [place], loading from the heap, and binding the value to [target_name].

  Takes [program] which is the lowered Go program.
  Takes [specs] which maps helper names to their specifications.
  Takes [panic_prop] which is the panic postcondition.
  Takes [strict] which selects strict progress checking.
  Takes [level] which is the execution semantics level (at least 4).
  Takes [loop_invs] which supplies loop invariants.
  Takes [target_name] which is the local register receiving the loaded value.
  Takes [place] which is the source memory place.
  Takes [normal_post] and [return_post] which are the statement postconditions.
  Takes [locals] and [heap] which are the pre-state environment and heap.
  Takes [addr] which is the resolved heap address.
  Takes [value] which is the loaded value.
  Takes [next_locals] which is the updated local environment.
*)
Lemma wp_hload_single
  program specs panic_prop strict level loop_invs
  target_name place normal_post return_post
  locals heap addr value next_locals :
  Nat.leb 4 level = true ->
  H.resolve_place (E.heap_program program) heap locals
    (E.lower_place program locals place) = H.Address addr ->
  Memory.load heap addr = Memory.Ok value ->
  StringOps4.assign_local target_name value locals = Some next_locals ->
  GoEffects.on_normal normal_post next_locals heap ->
  GoEffectsExt.wp program specs panic_prop strict level loop_invs
    (E.HLoad target_name place) normal_post return_post locals heap.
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
         Memory.Object Memory.object_type Memory.object_value Memory.object_origin
         Memory.type_equal Memory.typed Memory.zero Memory.read_path Memory.child_read
         Memory.field_read Words.typed Words.kind_eqb Words.value_kind
         Words.value_integer String.eqb Ascii.eqb Bool.eqb app option_map
         fst snd andb orb];
    try rewrite nth_error_app_last;
    repeat match goal with
    | |- context [Words.value_validb ?v] =>
        replace (Words.value_validb v) with true by rh_valid_close
    | |- context [Memory.scalar_valid ?k ?z] =>
        replace (Memory.scalar_valid k z) with true by rh_valid_close
    end);
  reflexivity.

(**
  [rh_step_alloc] symbolically executes one [E.HAllocate], [E.HStore], or [E.HLoad]
  weakest-precondition goal.
*)
Ltac rh_step_alloc :=
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HAllocate _ _) _ _ _ _ =>
      eapply wp_hallocate_single;
      [ cbn [E.types H.lookup String.eqb Ascii.eqb Bool.eqb]; reflexivity
      | rh_step_assign_local
      | repeat progress cbn [GoEffects.on_normal Memory.zero map fst snd Words.of_Z] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HStore _ _) _ _ _ _ =>
      eapply wp_hstore_single;
      [ rh_step_eval
      | rh_step_place
      | unfold Memory.store;
        repeat progress (
          try rewrite nth_error_app_last;
          cbn [Memory.Object Memory.object_type Memory.object_value Memory.object_origin
               Memory.typed Memory.zero Memory.write_path Memory.child_read
               Memory.field_read Memory.child_write Memory.field_write
               Memory.with_value Memory.bind Words.typed Words.kind_eqb
               Words.value_kind Words.value_integer Words.of_Z String.eqb Ascii.eqb
               Bool.eqb option_map fst snd andb orb];
          repeat match goal with
          | |- context [Words.value_validb ?v] =>
              replace (Words.value_validb v) with true by rh_valid_close
          | |- context [Memory.scalar_valid ?k ?z] =>
              replace (Memory.scalar_valid k z) with true by rh_valid_close
          end;
          try rewrite put_nth_app_last);
        reflexivity
      | cbn [GoEffects.on_normal] ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HLoad _ _) _ _ _ _ =>
      eapply wp_hload_single;
      [ reflexivity
      | rh_step_place
      | unfold Memory.load;
        repeat progress (
          try rewrite nth_error_app_last;
          cbn [Memory.Object Memory.object_type Memory.object_value Memory.object_origin
               Memory.typed Memory.zero Memory.read_path Memory.child_read
               Memory.field_read Words.typed Words.kind_eqb Words.value_kind
               Words.value_integer Words.of_Z String.eqb Ascii.eqb Bool.eqb
               option_map fst snd andb orb];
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
