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

From Stdlib Require Import String List Bool.
From RocqHopper.RIR Require Import Syntax Ops Semantics.
From RocqHopper.Rules Require Import Rule Kind.
Import ListNotations.
Open Scope string_scope.
Open Scope rule_scope.

(**
  [no_blocking_in_nonblocking] forbids sleeping, blocking timers, forced GC, and process
  exit inside functions marked [//rocq:nonblocking].
*)
Definition no_blocking_in_nonblocking : rule :=
  forbid_call
    "periwinkle/no-blocking-in-nonblocking"
    "blocking or process-halting call inside nonblocking code"
    "nonblocking"
    [ go_func "time.Sleep";
      go_func "time.After";
      go_func "time.Tick";
      go_func "runtime.GC";
      go_func "os.Exit" ].

(**
  [no_expensive_or_leaking_in_loop] forbids timer leaks, forced GC, regex compilation,
  and repeated confined root opens inside loops.
*)
Definition no_expensive_or_leaking_in_loop : rule :=
  forbid_call
    "periwinkle/no-expensive-or-leaking-in-loop"
    "timer leak, GC trigger, regex compile, or root open inside a loop"
    "loop"
    [ go_func "time.After";
      go_func "time.Tick";
      go_func "runtime.GC";
      go_func "regexp.Compile";
      go_func "regexp.MustCompile";
      go_func "os.OpenRoot" ].

(**
  [no_panicking_helpers_in_nopanic] forbids unchecked wire writers, panicking regex
  constructors, and process exit inside [//rocq:nopanic] functions.
*)
Definition no_panicking_helpers_in_nopanic : rule :=
  forbid_call
    "periwinkle/no-panicking-helpers-in-nopanic"
    "panicking helper called inside a nopanic function"
    "nopanic"
    [ go_func "piko.sh/periwinkle/wire.WriteFrameHeaderUnchecked";
      go_func "piko.sh/periwinkle/wire.CheckIndex";
      go_func "regexp.MustCompile";
      go_func "os.Exit" ].

(**
  [rules] exports all declarative Periwinkle [forbid_call] rule instances.
*)
Definition rules : list rule :=
  [ no_blocking_in_nonblocking;
    no_expensive_or_leaking_in_loop;
    no_panicking_helpers_in_nopanic ].

(**
  [rules_wf] proves every declared [forbid_call] rule well-formed without axioms.
*)
Example rules_wf : wf_rules rules = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [is_view_read_op] reports whether an operation reads memory or projects a field from a
  view.

  Takes [operation] ([op]) which is the RIR instruction opcode.
*)
Definition is_view_read_op (operation : op) : bool :=
  match operation with
  | Op_load | Op_field | Op_index => true
  | _ => false
  end.

(**
  [is_view_forbidden_op] reports whether an operation mutates state, allocates,
  releases, calls out, spawns concurrency, or panics.

  Takes [operation] ([op]) which is the RIR instruction opcode.
*)
Definition is_view_forbidden_op (operation : op) : bool :=
  match operation with
  | Op_alloc
  | Op_store
  | Op_release
  | Op_call
  | Op_defer
  | Op_rundefers
  | Op_spawn
  | Op_abort
  | Op_recover
  | Op_typeassert
  | Op_mapupdate
  | Op_mapdelete
  | Op_makechan
  | Op_select => true
  | _ => false
  end.

(**
  [is_view_selector_excluded_op] excludes effectful non-view functions from
  [periwinkle/generated-view-safety] while still testing pure views for accidental
  [Op_abort], [Op_typeassert], [Op_recover], [TUnwind], or [TUnreachable].

  Takes [operation] ([op]) which is the RIR instruction opcode.
*)
Definition is_view_selector_excluded_op (operation : op) : bool :=
  match operation with
  | Op_alloc
  | Op_store
  | Op_release
  | Op_call
  | Op_defer
  | Op_rundefers
  | Op_spawn
  | Op_mapupdate
  | Op_mapdelete
  | Op_makechan
  | Op_select => true
  | _ => false
  end.

(**
  [is_safe_terminator] reports whether a block terminator avoids panic unwind and
  undefined unreachable paths.

  Takes [terminator] ([term]) which is the block terminator.
*)
Definition is_safe_terminator (terminator : term) : bool :=
  match terminator with
  | TUnwind | TUnreachable => false
  | _ => true
  end.

(**
  [applies_view_safety] selects read-only, non-allocating, call-free view functions that
  perform at least one view read.

  Takes [function] ([func]) which is the lowered RIR function.
*)
Definition applies_view_safety (function : func) : bool :=
  existsb
    (fun current_block =>
      existsb (fun instruction => is_view_read_op (i_op instruction))
        (b_instrs current_block))
    (f_blocks function) &&
  forallb
    (fun current_block =>
      forallb
        (fun instruction => negb (is_view_selector_excluded_op (i_op instruction)))
        (b_instrs current_block))
    (f_blocks function).

(**
  [check_view_safety] checks that every instruction in [function] is pure and read-only
  without aborts, type assertions, or unsafe terminators.

  Takes [function] ([func]) which is the lowered RIR function.
*)
Definition check_view_safety (function : func) : bool :=
  forallb
    (fun current_block =>
      is_safe_terminator (b_term current_block) &&
      forallb
        (fun instruction => negb (is_view_forbidden_op (i_op instruction)))
        (b_instrs current_block))
    (f_blocks function).

(**
  [is_call_boundary_forbidden_op] identifies operations forbidden inside generated
  call-boundary wrappers and verifiers.

  Takes [operation] ([op]) which is the RIR instruction opcode.
*)
Definition is_call_boundary_forbidden_op (operation : op) : bool :=
  match operation with
  | Op_release
  | Op_defer
  | Op_rundefers
  | Op_spawn
  | Op_abort
  | Op_recover
  | Op_makechan
  | Op_select => true
  | _ => false
  end.

(**
  [is_call_op] reports whether [operation] is [Op_call].

  Takes [operation] ([op]) which is the RIR instruction opcode.
*)
Definition is_call_op (operation : op) : bool :=
  match operation with
  | Op_call => true
  | _ => false
  end.

(**
  [call_payload_non_releasing] checks that a call instruction declares no released
  pointer arguments.

  Takes [instruction] ([instr]) which is the RIR instruction to inspect.
*)
Definition call_payload_non_releasing (instruction : instr) : bool :=
  match i_op instruction, i_pay instruction with
  | Op_call, PCall (_ :: _) => false
  | _, _ => true
  end.

(**
  [applies_call_boundary] selects functions containing at least one call and no
  concurrency, defer, or explicit abort instructions.

  Takes [function] ([func]) which is the lowered RIR function.
*)
Definition applies_call_boundary (function : func) : bool :=
  existsb
    (fun current_block =>
      existsb (fun instruction => is_call_op (i_op instruction))
        (b_instrs current_block))
    (f_blocks function) &&
  forallb
    (fun current_block =>
      forallb
        (fun instruction => negb (is_call_boundary_forbidden_op (i_op instruction)))
        (b_instrs current_block))
    (f_blocks function).

(**
  [check_call_boundary] checks that every instruction and terminator in [function]
  respects Periwinkle's non-releasing, panic-free call boundary.

  Takes [function] ([func]) which is the lowered RIR function.
*)
Definition check_call_boundary (function : func) : bool :=
  forallb
    (fun current_block =>
      is_safe_terminator (b_term current_block) &&
      forallb
        (fun instruction =>
          negb (is_call_boundary_forbidden_op (i_op instruction)) &&
          call_payload_non_releasing instruction)
        (b_instrs current_block))
    (f_blocks function).

(**
  [heap_liveness_preserved] states that two heaps have identical object count,
  allocation status, and allocation sites.

  Takes [initial_heap] ([heap]) which is the heap at function entry.
  Takes [current_heap] ([heap]) which is the heap at a reachable state.
*)
Definition heap_liveness_preserved (initial_heap current_heap : heap) : Prop :=
  h_next current_heap = h_next initial_heap /\
  (forall object_id, h_status current_heap object_id = h_status initial_heap object_id) /\
  (forall object_id, h_site current_heap object_id = h_site initial_heap object_id).

(**
  [view_safety_property] states that every reachable execution state of [function]
  executes only read-only non-aborting instructions, avoids unsafe terminators, and
  preserves heap liveness.

  Takes [function] ([func]) which is the lowered RIR function.
*)
Definition view_safety_property (function : func) : Prop :=
  forall world_fn values initial_heap step_count block_id instructions
      environment current_heap,
    steps world_fn function step_count
      (Semantics.start function values initial_heap)
      (Run block_id instructions environment current_heap) ->
    heap_liveness_preserved initial_heap current_heap /\
    (forall instruction remaining,
      instructions = instruction :: remaining ->
      is_view_forbidden_op (i_op instruction) = false) /\
    (forall current_block,
      find_block block_id (f_blocks function) = Some current_block ->
      is_safe_terminator (b_term current_block) = true).

(**
  [call_boundary_property] states that every reachable execution state of [function]
  avoids forbidden operations, keeps call payloads non-releasing, and avoids unsafe
  block terminators.

  Takes [function] ([func]) which is the lowered RIR function.
*)
Definition call_boundary_property (function : func) : Prop :=
  forall world_fn values initial_heap step_count block_id instructions
      environment current_heap,
    steps world_fn function step_count
      (Semantics.start function values initial_heap)
      (Run block_id instructions environment current_heap) ->
    (forall instruction remaining,
      instructions = instruction :: remaining ->
      is_call_boundary_forbidden_op (i_op instruction) = false /\
      call_payload_non_releasing instruction = true) /\
    (forall current_block,
      find_block block_id (f_blocks function) = Some current_block ->
      is_safe_terminator (b_term current_block) = true).

(**
  [from_function] is the reachable-configuration invariant stating that every queued
  instruction belongs to some block of [function].

  Takes [function] ([func]) which is the lowered RIR function.
  Takes [configuration] ([config]) which is the current machine state.
*)
Definition from_function (function : func) (configuration : config) : Prop :=
  match configuration with
  | Run _ instructions _ _ =>
      forall instruction,
        In instruction instructions ->
        exists current_block,
          In current_block (f_blocks function) /\
          In instruction (b_instrs current_block)
  | _ => True
  end.

(**
  [find_block_member] lifts [find_block_in] to list membership.

  Takes [function] ([func]) which is the lowered RIR function.
  Takes [block_id] ([nat]) which is the block identifier.
  Takes [current_block] ([block]) which is the resolved block.
*)
Lemma find_block_member : forall function block_id current_block,
  find_block block_id (f_blocks function) = Some current_block ->
  In current_block (f_blocks function).
Proof.
  intros function block_id current_block Hfind.
  exact (proj1 (find_block_in _ _ _ Hfind)).
Qed.

(**
  [step_preserves_from_function] proves that one small step preserves [from_function].
*)
Lemma step_preserves_from_function :
  forall world_fn function state_before state_after,
    from_function function state_before ->
    step world_fn function state_before state_after ->
    from_function function state_after.
Proof.
  intros world_fn function state_before state_after Hbefore Hstep.
  destruct Hstep as
    [block_id instruction remaining environment current_heap operand_values outcome _ _
    | block_id instruction remaining environment current_heap _
    | block_id environment current_heap current_block next_state _ Hnext
    | block_id environment current_heap _];
    cbn in *.
  - destruct outcome as [result_value next_heap | |]; cbn.
    + intros next_instr Hin.
      apply Hbefore.
      right.
      exact Hin.
    + exact I.
    + exact I.
  - exact I.
  - destruct next_state as [target_id target_instrs target_env target_heap | | |];
      cbn.
    + destruct (term_next_run _ _ _ _ _ _ _ _ _ Hnext) as [Hinstrs _].
      subst target_instrs.
      intros target_instr Hin.
      unfold block_instrs in Hin.
      destruct (find_block target_id (f_blocks function)) as [target_block |] eqn:Efind.
      * exists target_block.
        split.
        -- exact (find_block_member _ _ _ Efind).
        -- exact Hin.
      * destruct Hin.
    + exact I.
    + exact I.
    + exact I.
  - exact I.
Qed.

(**
  [steps_preserves_from_function] lifts [step_preserves_from_function] to multi-step
  executions.
*)
Lemma steps_preserves_from_function :
  forall world_fn function step_count state_before state_after,
    steps world_fn function step_count state_before state_after ->
    from_function function state_before ->
    from_function function state_after.
Proof.
  intros world_fn function step_count state_before state_after Hsteps.
  induction Hsteps as [state0 | count state1 state2 state3 Hone Hrest IH].
  - intro Hinv.
    exact Hinv.
  - intro Hinv.
    apply IH.
    exact (step_preserves_from_function _ _ _ _ Hinv Hone).
Qed.

(**
  [start_from_function] establishes [from_function] for the initial configuration
  [start].
*)
Lemma start_from_function : forall function values initial_heap,
  from_function function (Semantics.start function values initial_heap).
Proof.
  intros function values initial_heap.
  unfold Semantics.start, block_instrs.
  cbn.
  intros instruction Hin.
  destruct (find_block (f_entry function) (f_blocks function)) as [entry_block |] eqn:Efind.
  - exists entry_block.
    split.
    + exact (find_block_member _ _ _ Efind).
    + exact Hin.
  - destruct Hin.
Qed.

(**
  [effect_preserves_liveness] states that a primitive RIR effect neither allocates,
  stores, releases, nor calls into an arbitrary external world.

  Takes [eff] ([effect]) which is the instruction effect.
*)
Definition effect_preserves_liveness (eff : effect) : Prop :=
  match eff with
  | EAlloc | EStore _ _ | ERelease _ | ECall _ => False
  | _ => True
  end.

(**
  [outcome_effect_preserves_liveness] lifts [effect_preserves_liveness] through
  [outcome_effect].
*)
Lemma outcome_effect_preserves_liveness : forall outcome_kind completed,
  effect_preserves_liveness completed ->
  effect_preserves_liveness (outcome_effect outcome_kind completed).
Proof.
  intros outcome_kind completed Hcomp.
  destruct outcome_kind; cbn; auto.
Qed.

(**
  [op_effect_view_pure] proves that no instruction accepted by [is_view_forbidden_op =
  false] produces [EAlloc], [EStore], [ERelease], or [ECall].
*)
Lemma op_effect_view_pure :
  forall lang_profile result_ty pay operation operand_values,
    is_view_forbidden_op operation = false ->
    effect_preserves_liveness
      (op_effect lang_profile result_ty pay operation operand_values).
Proof.
  intros lang_profile result_ty pay operation operand_values Hnot_forb.
  destruct operation; try discriminate;
    unfold op_effect, step_const, step_copy, step_neg, step_not, step_bitnot,
      step_numeric_arith, step_arith, step_numeric_divide, step_divide,
      step_bits, step_shift, step_equal, step_compare, step_numeric_convert,
      step_convert, step_load, step_fieldaddr, step_field, step_view,
      step_float_bitcast, step_float_function, float_binary_step,
      numeric_result, float_result, fit, EHavoc;
    repeat match goal with
    | |- effect_preserves_liveness (outcome_effect _ _) =>
        apply outcome_effect_preserves_liveness
    | |- effect_preserves_liveness (match ?disc with _ => _ end) =>
        destruct disc
    end;
    exact I.
Qed.

(**
  [exec_view_preserves_heap] proves that executing one instruction permitted by
  [is_view_forbidden_op = false] preserves heap liveness.
*)
Lemma exec_view_preserves_heap :
  forall world_fn lang_profile instruction operand_values current_heap result_value next_heap,
    is_view_forbidden_op (i_op instruction) = false ->
    exec world_fn lang_profile instruction operand_values current_heap
      (IOk result_value next_heap) ->
    heap_liveness_preserved current_heap next_heap.
Proof.
  intros world_fn lang_profile instruction operand_values current_heap result_value next_heap
    Hallowed Hexec.
  pose proof (op_effect_view_pure lang_profile (i_ty instruction) (i_pay instruction)
    (i_op instruction) operand_values Hallowed) as Hpure.
  inversion Hexec; subst;
    try (unfold heap_liveness_preserved; auto);
    try (match goal with
         | Hstop : stop_of ?acc = Some (IOk _ _) |- _ =>
             destruct acc; discriminate
         end);
    try (match goal with
         | Heff : op_effect _ _ _ _ _ = _ |- _ =>
             rewrite Heff in Hpure; contradiction
         end).
  destruct (choice_writes wr).
  - assumption.
  - subst.
    unfold heap_liveness_preserved.
    auto.
Qed.

(**
  [heap_liveness_trans] proves transitivity of [heap_liveness_preserved].
*)
Lemma heap_liveness_trans : forall heap_a heap_b heap_c,
  heap_liveness_preserved heap_a heap_b ->
  heap_liveness_preserved heap_b heap_c ->
  heap_liveness_preserved heap_a heap_c.
Proof.
  intros heap_a heap_b heap_c [Hn1 [Hs1 Hsi1]] [Hn2 [Hs2 Hsi2]].
  unfold heap_liveness_preserved.
  repeat split.
  - congruence.
  - intro object_id.
    rewrite Hs2.
    exact (Hs1 object_id).
  - intro object_id.
    rewrite Hsi2.
    exact (Hsi1 object_id).
Qed.

(**
  [config_heap_preserved] lifts [heap_liveness_preserved] to configurations.
*)
Definition config_heap_preserved (initial_heap : heap) (configuration : config) : Prop :=
  match configuration with
  | Run _ _ _ current_heap => heap_liveness_preserved initial_heap current_heap
  | Done _ _ => True
  | Failed => True
  | Wrong _ => True
  end.

(**
  [step_view_preserves_heap] proves that one step of a view-safe function preserves heap
  liveness.
*)
Lemma step_view_preserves_heap :
  forall world_fn function initial_heap state_before state_after,
    check_view_safety function = true ->
    from_function function state_before ->
    config_heap_preserved initial_heap state_before ->
    step world_fn function state_before state_after ->
    config_heap_preserved initial_heap state_after.
Proof.
  intros world_fn function initial_heap state_before state_after Hcheck Hfrom Hpres Hstep.
  destruct Hstep as
    [block_id instruction remaining environment current_heap operand_values outcome _ Hexec
    | block_id instruction remaining environment current_heap _
    | block_id environment current_heap current_block next_state _ Hnext
    | block_id environment current_heap _];
    cbn in *.
  - destruct outcome as [result_value next_heap | |]; cbn; [| exact I | exact I].
    destruct (Hfrom instruction (or_introl eq_refl)) as [owner_block [Hin_block Hin_instr]].
    unfold check_view_safety in Hcheck.
    rewrite forallb_forall in Hcheck.
    specialize (Hcheck owner_block Hin_block).
    apply Bool.andb_true_iff in Hcheck.
    destruct Hcheck as [_ Hinstrs].
    rewrite forallb_forall in Hinstrs.
    specialize (Hinstrs instruction Hin_instr).
    apply Bool.negb_true_iff in Hinstrs.
    pose proof (exec_view_preserves_heap _ _ _ _ _ _ _ Hinstrs Hexec) as Hstep_heap.
    exact (heap_liveness_trans initial_heap current_heap next_heap Hpres Hstep_heap).
  - exact I.
  - destruct next_state as [target_id target_instrs target_env target_heap | | |];
      cbn; [| exact I | exact I | exact I].
    destruct (term_next_run _ _ _ _ _ _ _ _ _ Hnext) as [_ [Hheap _]].
    subst target_heap.
    exact Hpres.
  - exact I.
Qed.

(**
  [view_safety_sound] proves [check_view_safety] sound for [view_safety_property] with
  zero axioms.

  Takes [function] ([func]) which is the checked RIR function.
*)
Theorem view_safety_sound : forall function,
  check_view_safety function = true -> view_safety_property function.
Proof.
  intros function Hcheck world_fn values initial_heap step_count block_id
    instructions environment current_heap Hsteps.
  assert (Hboth : forall count state_before state_after,
    steps world_fn function count state_before state_after ->
    from_function function state_before ->
    config_heap_preserved initial_heap state_before ->
    from_function function state_after /\
    config_heap_preserved initial_heap state_after).
  {
    intros count state_before state_after Hrun.
    induction Hrun as [state0 | m state1 state2 state3 Hone Hrest IH].
    - intros Hfrom Hpres.
      split; assumption.
    - intros Hfrom Hpres.
      apply IH.
      + exact (step_preserves_from_function _ _ _ _ Hfrom Hone).
      + exact (step_view_preserves_heap _ _ _ _ _ Hcheck Hfrom Hpres Hone).
  }
  assert (Hstart_heap :
    config_heap_preserved initial_heap
      (Semantics.start function values initial_heap)).
  {
    unfold Semantics.start, config_heap_preserved, heap_liveness_preserved.
    auto.
  }
  destruct (Hboth _ _ _ Hsteps (start_from_function function values initial_heap) Hstart_heap)
    as [Hfrom_end Hheap_end].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hheap_end.
  - intros instruction remaining Heq.
    subst instructions.
    destruct (Hfrom_end instruction (or_introl eq_refl))
      as [owner_block [Hin_block Hin_instr]].
    unfold check_view_safety in Hcheck.
    rewrite forallb_forall in Hcheck.
    specialize (Hcheck owner_block Hin_block).
    apply Bool.andb_true_iff in Hcheck.
    destruct Hcheck as [_ Hinstrs].
    rewrite forallb_forall in Hinstrs.
    specialize (Hinstrs instruction Hin_instr).
    apply Bool.negb_true_iff.
    exact Hinstrs.
  - intros current_block Hfind.
    pose proof (find_block_member _ _ _ Hfind) as Hin_block.
    unfold check_view_safety in Hcheck.
    rewrite forallb_forall in Hcheck.
    specialize (Hcheck current_block Hin_block).
    apply Bool.andb_true_iff in Hcheck.
    exact (proj1 Hcheck).
Qed.

(**
  [call_boundary_sound] proves [check_call_boundary] sound for [call_boundary_property]
  with zero axioms.

  Takes [function] ([func]) which is the checked RIR function.
*)
Theorem call_boundary_sound : forall function,
  check_call_boundary function = true -> call_boundary_property function.
Proof.
  intros function Hcheck world_fn values initial_heap step_count block_id
    instructions environment current_heap Hsteps.
  pose proof (steps_preserves_from_function _ _ _ _ _ Hsteps
    (start_from_function function values initial_heap)) as Hfrom_end.
  split.
  - intros instruction remaining Heq.
    subst instructions.
    destruct (Hfrom_end instruction (or_introl eq_refl))
      as [owner_block [Hin_block Hin_instr]].
    unfold check_call_boundary in Hcheck.
    rewrite forallb_forall in Hcheck.
    specialize (Hcheck owner_block Hin_block).
    apply Bool.andb_true_iff in Hcheck.
    destruct Hcheck as [_ Hinstrs].
    rewrite forallb_forall in Hinstrs.
    specialize (Hinstrs instruction Hin_instr).
    apply Bool.andb_true_iff in Hinstrs.
    destruct Hinstrs as [Hnot_forb Hnon_rel].
    split.
    + apply Bool.negb_true_iff.
      exact Hnot_forb.
    + exact Hnon_rel.
  - intros current_block Hfind.
    pose proof (find_block_member _ _ _ Hfind) as Hin_block.
    unfold check_call_boundary in Hcheck.
    rewrite forallb_forall in Hcheck.
    specialize (Hcheck current_block Hin_block).
    apply Bool.andb_true_iff in Hcheck.
    exact (proj1 Hcheck).
Qed.

(**
  [kinds] exports Periwinkle's proved-sound custom RIR checker kinds for [rh rules
  build] and [PROVED-CHECKER] discharge.
*)
Definition kinds : list kind :=
  [ mk_kind
      "periwinkle/generated-view-safety"
      "read-only view function contains an abort, type assertion, mutation, or unsafe terminator"
      applies_view_safety
      view_safety_property
      check_view_safety
      view_safety_sound;
    mk_kind
      "periwinkle/generated-call-boundary"
      "generated call-boundary function contains a forbidden op, releasing call, or unsafe terminator"
      applies_call_boundary
      call_boundary_property
      check_call_boundary
      call_boundary_sound ].
