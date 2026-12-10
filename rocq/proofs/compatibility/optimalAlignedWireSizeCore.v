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
From RH.Subjects.proofs.compatibility.optimalAlignedWireSizeCore Require Import
  optimalAlignedWireSizeCore_contract_subject.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [align_up_wire_specs] gives [alignUpWire] a heap-preserving specification used to
  verify calls from [optimalAlignedWireSizeCore].

  Takes [fn_id] ([string]) which is the callee identifier queried.
*)
Local Definition align_up_wire_specs (fn_id : string) : Sem.spec :=
  if String.eqb fn_id "alignUpWire" then
    Sem.HSpec (fun _ _ => True) (fun _ heap _ post_heap => post_heap = heap)
  else
    Sem.no_spec.

(**
  [ty_eqb] decides equality on the subset of [Memory.mem_type] values used by the
  lightweight type checker.

  Takes [left_ty] and [right_ty] ([Memory.mem_type]) which are the two types to compare.
*)
Local Definition ty_eqb (left_ty right_ty : Memory.mem_type) : bool :=
  match left_ty, right_ty with
  | Memory.Scalar Core.TInt, Memory.Scalar Core.TInt
  | Memory.Scalar Core.TBool, Memory.Scalar Core.TBool
  | Memory.Interface, Memory.Interface => true
  | Memory.Word kind1, Memory.Word kind2 => Words.kind_eqb kind1 kind2
  | _, _ => false
  end.

(**
  [env_eqb] checks that every binding in [left_env] appears with the same type in
  [right_env] and that both environments have equal length.

  Takes [left_env] and [right_env] ([list (string * Memory.mem_type)]) which are the
  typing environments being compared.
*)
Local Definition env_eqb (left_env right_env : list (string * Memory.mem_type)) : bool :=
  Nat.eqb (List.length left_env) (List.length right_env) &&
  forallb
    (fun '(slot_name, slot_ty) =>
      match H.lookup slot_name right_env with
      | Some other_ty => ty_eqb slot_ty other_ty
      | None => false
      end)
    left_env.

(**
  [val_ty] infers a supported scalar or word type for a literal [Memory.mem_value].

  Takes [val] ([Memory.mem_value]) which is the constant value to classify.
*)
Local Definition val_ty (val : Memory.mem_value) : option Memory.mem_type :=
  if Memory.typed (Memory.Scalar Core.TInt) val then
    Some (Memory.Scalar Core.TInt)
  else if Memory.typed (Memory.Scalar Core.TBool) val then
    Some (Memory.Scalar Core.TBool)
  else if Memory.typed (Memory.Word Uint32) val then
    Some (Memory.Word Uint32)
  else if Memory.typed (Memory.Word Uint64) val then
    Some (Memory.Word Uint64)
  else
    None.

(**
  [expr_ty] computes the static type of an [E.expr] under typing environment [ty_env].

  Takes [ty_env] ([list (string * Memory.mem_type)]) which maps register names to their
  types.
  Takes [expr] ([E.expr]) which is the expression to type-check.
*)
Local Fixpoint expr_ty
    (ty_env : list (string * Memory.mem_type))
    (expr : E.expr) : option Memory.mem_type :=
  match expr with
  | E.EValue val => val_ty val
  | E.ERegister slot_name => H.lookup slot_name ty_env
  | E.EBinary op lhs rhs =>
      match expr_ty ty_env lhs, expr_ty ty_env rhs with
      | Some (Memory.Scalar Core.TInt), Some (Memory.Scalar Core.TInt) =>
          Some
            (match op with
             | Core.BAdd | Core.BSub | Core.BMul => Memory.Scalar Core.TInt
             | _ => Memory.Scalar Core.TBool
             end)
      | Some (Memory.Scalar Core.TBool), Some (Memory.Scalar Core.TBool) =>
          match op with
          | Core.BEq => Some (Memory.Scalar Core.TBool)
          | _ => None
          end
      | _, _ => None
      end
  | _ => None
  end.

(**
  [num_ty] computes the static result type of a numeric operation [op] applied to
  argument expressions [arg_exprs].

  Takes [ty_env] ([list (string * Memory.mem_type)]) which maps register names to their
  types.
  Takes [op] ([Numeric.operation]) which is the numeric operator.
  Takes [arg_exprs] ([list E.expr]) which are the operand expressions.
*)
Local Definition num_ty
    (ty_env : list (string * Memory.mem_type))
    (op : Numeric.operation)
    (arg_exprs : list E.expr) : option Memory.mem_type :=
  match op, arg_exprs with
  | Numeric.Binary _, [lhs; rhs] =>
      match expr_ty ty_env lhs, expr_ty ty_env rhs with
      | Some (Memory.Word kind1), Some (Memory.Word kind2) =>
          if Words.kind_eqb kind1 kind2 then Some (Memory.Word kind1) else None
      | _, _ => None
      end
  | Numeric.Compare _, [lhs; rhs] =>
      match expr_ty ty_env lhs, expr_ty ty_env rhs with
      | Some (Memory.Word kind1), Some (Memory.Word kind2) =>
          if Words.kind_eqb kind1 kind2 then Some (Memory.Scalar Core.TBool) else None
      | _, _ => None
      end
  | Numeric.Convert target, [arg] =>
      match expr_ty ty_env arg with
      | Some (Memory.Scalar Core.TInt) | Some (Memory.Word _) =>
          Some
            (match target with
             | Numeric.Scalar64 => Memory.Scalar Core.TInt
             | Numeric.Word32 kind => Memory.Word kind
             end)
      | _ => None
      end
  | _, _ => None
  end.

(**
  [bind_ty] records or checks an assignment of a non-interface type [slot_ty] to
  [slot_name] in [ty_env].

  Takes [ty_env] ([list (string * Memory.mem_type)]) which is the current typing
  environment.
  Takes [slot_name] ([string]) which is the register being assigned.
  Takes [slot_ty] ([Memory.mem_type]) which is the assigned type.
*)
Local Definition bind_ty
    (ty_env : list (string * Memory.mem_type))
    (slot_name : string)
    (slot_ty : Memory.mem_type) : option (list (string * Memory.mem_type)) :=
  if ty_eqb slot_ty Memory.Interface then
    None
  else
    match H.lookup slot_name ty_env with
    | Some prev_ty => if ty_eqb prev_ty slot_ty then Some ty_env else None
    | None => Some ((slot_name, slot_ty) :: ty_env)
    end.

(**
  [exprs_ty] checks that a list of expressions matches a list of expected types element
  by element.

  Takes [ty_env] ([list (string * Memory.mem_type)]) which is the typing environment.
  Takes [exprs] ([list E.expr]) which are the expressions to check.
  Takes [tys] ([list Memory.mem_type]) which are the expected types.
*)
Local Fixpoint exprs_ty
    (ty_env : list (string * Memory.mem_type))
    (exprs : list E.expr)
    (tys : list Memory.mem_type) : bool :=
  match exprs, tys with
  | [], [] => true
  | head_expr :: tail_exprs, head_ty :: tail_tys =>
      match expr_ty ty_env head_expr with
      | Some inferred_ty =>
          ty_eqb inferred_ty head_ty && exprs_ty ty_env tail_exprs tail_tys
      | None => false
      end
  | _, _ => false
  end.

(**
  [check_stmt] checks straight-line and branching statements against [ty_env], returning
  [Some (Some next_env)] on normal exit and [Some None] when all paths return.

  Takes [prog] ([E.program]) which is the lowered Go program.
  Takes [ret_tys] ([list Memory.mem_type]) which are the expected return types.
  Takes [ty_env] ([list (string * Memory.mem_type)]) which is the input typing
  environment.
  Takes [stmt] ([E.stmt]) which is the statement to check.
*)
Local Fixpoint check_stmt
    (prog : E.program)
    (ret_tys : list Memory.mem_type)
    (ty_env : list (string * Memory.mem_type))
    (stmt : E.stmt) : option (option (list (string * Memory.mem_type))) :=
  match stmt with
  | E.HSkip => Some (Some ty_env)
  | E.HReturn res_exprs =>
      if exprs_ty ty_env res_exprs ret_tys then Some None else None
  | E.HAssign slot_name rhs =>
      match expr_ty ty_env rhs with
      | Some slot_ty => option_map Some (bind_ty ty_env slot_name slot_ty)
      | None => None
      end
  | E.HNumeric slot_name op arg_exprs =>
      match num_ty ty_env op arg_exprs with
      | Some slot_ty => option_map Some (bind_ty ty_env slot_name slot_ty)
      | None => None
      end
  | E.HSeq first_stmt second_stmt =>
      match check_stmt prog ret_tys ty_env first_stmt with
      | Some (Some mid_env) => check_stmt prog ret_tys mid_env second_stmt
      | Some None => Some None
      | None => None
      end
  | E.HIf cond then_stmt else_stmt =>
      match expr_ty ty_env cond,
            check_stmt prog ret_tys ty_env then_stmt,
            check_stmt prog ret_tys ty_env else_stmt with
      | Some (Memory.Scalar Core.TBool), Some (Some then_env), Some (Some else_env) =>
          if env_eqb then_env else_env && env_eqb else_env then_env then
            Some (Some then_env)
          else
            None
      | Some (Memory.Scalar Core.TBool), Some None, Some branch_env
      | Some (Memory.Scalar Core.TBool), Some branch_env, Some None =>
          Some branch_env
      | _, _, _ => None
      end
  | E.HCall [dest] fn_id arg_exprs =>
      match SliceOps.slice_call prog fn_id, arg_exprs with
      | Some SliceOps.Len, [E.ERegister slice_name] =>
          match H.lookup slice_name ty_env with
          | Some Memory.Interface =>
              option_map Some (bind_ty ty_env dest (Memory.Scalar Core.TInt))
          | _ => None
          end
      | Some SliceOps.Get, [E.ERegister slice_name; E.ERegister idx_name] =>
          match H.lookup slice_name ty_env, H.lookup idx_name ty_env with
          | Some Memory.Interface, Some (Memory.Scalar Core.TInt) =>
              option_map Some (bind_ty ty_env dest (Memory.Scalar Core.TInt))
          | _, _ => None
          end
      | _, _ => None
      end
  | _ => None
  end.

(**
  [env_ok] relates a static typing environment [ty_env] to a runtime environment [env]
  and heap [heap], ensuring exact domain agreement, value typing, and [uint32] slice
  bounds on interface registers.

  Takes [ty_env] ([list (string * Memory.mem_type)]) which is the static typing
  environment.
  Takes [env] ([E.env]) which is the runtime local environment.
  Takes [heap] ([Memory.heap]) which is the runtime heap.
*)
Local Definition env_ok
    (ty_env : list (string * Memory.mem_type))
    (env : E.env)
    (heap : Memory.heap) : Prop :=
  (forall slot_name slot_ty,
    H.lookup slot_name ty_env = Some slot_ty ->
    ty_eqb slot_ty slot_ty = true /\
    exists val, H.lookup slot_name env = Some val /\ Memory.typed slot_ty val = true) /\
  (forall slot_name val,
    H.lookup slot_name env = Some val ->
    exists slot_ty, H.lookup slot_name ty_env = Some slot_ty) /\
  (forall slot_name val,
    H.lookup slot_name ty_env = Some Memory.Interface ->
    H.lookup slot_name env = Some val ->
    SliceOps.elems_in 0 4294967296
      (SliceOps.contents heap (SliceOps.blk (SliceOps.hdr_raw val))) /\
    Z.of_nat (SliceOps.len (SliceOps.hdr_raw val)) < Core.int64_half).

(**
  [post_ok] lifts an optional exit typing environment [opt_env] to an obligation on the
  normal postcondition of [post].

  Takes [opt_env] ([option (list (string * Memory.mem_type))]) which is [Some G'] if
  control may fall through or [None] if all paths return.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [heap] ([Memory.heap]) which is the unchanged heap.
*)
Local Definition post_ok
    (opt_env : option (list (string * Memory.mem_type)))
    (post : GoEffects.posts)
    (heap : Memory.heap) : Prop :=
  match opt_env with
  | Some next_ty_env =>
      forall next_env,
        env_ok next_ty_env next_env heap -> GoEffects.on_normal post next_env heap
  | None => True
  end.

(**
  [no_touch] checks syntactically that a straight-line statement never writes any
  register listed in [keys].

  Takes [prog] ([E.program]) which is the lowered Go program.
  Takes [keys] ([list string]) which are the protected register names.
  Takes [stmt] ([E.stmt]) which is the statement to inspect.
*)
Local Fixpoint no_touch (prog : E.program) (keys : list string) (stmt : E.stmt) : bool :=
  match stmt with
  | E.HSkip | E.HReturn _ => true
  | E.HAssign slot_name _ | E.HNumeric slot_name _ _ =>
      forallb (fun key => negb (String.eqb key slot_name)) keys
  | E.HSeq first_stmt second_stmt | E.HIf _ first_stmt second_stmt =>
      no_touch prog keys first_stmt && no_touch prog keys second_stmt
  | E.HCall [slot_name] fn_id _ =>
      match SliceOps.slice_call prog fn_id with
      | Some _ => forallb (fun key => negb (String.eqb key slot_name)) keys
      | None => false
      end
  | _ => false
  end.

(**
  [ty_eqb_eq] proves soundness of [ty_eqb] with respect to propositional equality.

  Takes [left_ty] and [right_ty] ([Memory.mem_type]) which are the compared types.
*)
Local Lemma ty_eqb_eq left_ty right_ty : ty_eqb left_ty right_ty = true -> left_ty = right_ty.
Proof.
  destruct left_ty, right_ty;
  try destruct leaf;
  try destruct leaf0;
  cbn;
  try discriminate;
  try reflexivity.
  intro Heq.
  f_equal.
  apply Words.kind_eqb_true_iff.
  exact Heq.
Qed.

(**
  [typed_same_shape] shows that two values satisfying [Memory.typed] at the same
  supported type have identical runtime shape.

  Takes [slot_ty] ([Memory.mem_type]) which is the shared type.
  Takes [val1] and [val2] ([Memory.mem_value]) which are the two typed values.
*)
Local Lemma typed_same_shape slot_ty val1 val2 :
  ty_eqb slot_ty slot_ty = true ->
  Memory.typed slot_ty val1 = true ->
  Memory.typed slot_ty val2 = true ->
  StringOps4.H.same_shape val1 val2 = true.
Proof.
  destruct slot_ty; cbn; try discriminate.
  - destruct leaf; intros _ Htyped_first Htyped_second.
    + destruct (EntryHeap.typed_int_inv _ Htyped_first) as [? [-> _]],
               (EntryHeap.typed_int_inv _ Htyped_second) as [? [-> _]].
      reflexivity.
    + destruct (EntryHeap.typed_bool_inv _ Htyped_first) as [? ->],
               (EntryHeap.typed_bool_inv _ Htyped_second) as [? ->].
      reflexivity.
  - intros _ Htyped_first Htyped_second.
    destruct (EntryHeap.typed_interface_inv _ Htyped_first) as [? [-> Hv_first]],
             (EntryHeap.typed_interface_inv _ Htyped_second) as [? [-> Hv_second]].
    cbn in Hv_first, Hv_second |- *.
    rewrite Hv_first, Hv_second.
    reflexivity.
  - intros Hkind Htyped_first Htyped_second.
    destruct (EntryHeap.typed_word_inv _ _ Htyped_first) as [? [-> Hv_first]],
             (EntryHeap.typed_word_inv _ _ Htyped_second) as [? [-> Hv_second]].
    unfold StringOps4.H.same_shape, Words.value_validb.
    cbn.
    rewrite Hkind, Hv_first, Hv_second.
    reflexivity.
Qed.

(**
  [typed_of_Z] proves that [Words.of_Z] always produces a value well-typed at its word
  kind.

  Takes [word_kind] ([Words.kind]) which is the target word kind.
  Takes [val] ([Z]) which is the integer wrapped by [Words.of_Z].
*)
Local Lemma typed_of_Z word_kind val :
  Memory.typed (Memory.Word word_kind) (Memory.WordValue (Words.of_Z word_kind val)) = true.
Proof.
  unfold Memory.typed, Words.typed, Words.of_Z.
  cbn [Words.value_kind].
  rewrite (proj2 (Words.kind_eqb_true_iff _ _) eq_refl).
  rewrite GoEffectsExt.value_validb_normalize_ext.
  reflexivity.
Qed.

(**
  [assign_env_ok] proves that a well-typed assignment succeeds under both
  [H.assign_local] and [StringOps4.assign_local] and preserves [env_ok].

  Takes [ty_env] and [next_ty_env] ([list (string * Memory.mem_type)]) which are the
  before and after typing environments.
  Takes [env] ([E.env]) which is the runtime environment.
  Takes [heap] ([Memory.heap]) which is the runtime heap.
  Takes [slot_name] ([string]) which is the assigned register.
  Takes [slot_ty] ([Memory.mem_type]) which is the assigned type.
  Takes [val] ([Memory.mem_value]) which is the assigned value.
*)
Local Lemma assign_env_ok ty_env next_ty_env env heap slot_name slot_ty val :
  bind_ty ty_env slot_name slot_ty = Some next_ty_env ->
  ty_eqb slot_ty slot_ty = true ->
  Memory.typed slot_ty val = true ->
  env_ok ty_env env heap ->
  H.assign_local slot_name val env = Some (H.update slot_name val env) /\
  StringOps4.assign_local slot_name val env = Some (H.update slot_name val env) /\
  env_ok next_ty_env (H.update slot_name val env) heap.
Proof.
  intros Hbind Htt Hval (Htyped_bindings & Hdomain_closed & Hslice_bounds).
  unfold bind_ty in Hbind.
  destruct (ty_eqb slot_ty Memory.Interface) eqn:Hni; [discriminate |].
  assert (Hpair :
    H.assign_local slot_name val env = Some (H.update slot_name val env) /\
    forall key,
      H.lookup key next_ty_env =
        if String.eqb key slot_name then Some slot_ty else H.lookup key ty_env).
  {
    destruct (H.lookup slot_name ty_env) as [prev_ty |] eqn:Hlx.
    - destruct (ty_eqb prev_ty slot_ty) eqn:Heq; [| discriminate].
      injection Hbind as <-.
      apply ty_eqb_eq in Heq.
      subst prev_ty.
      destruct (Htyped_bindings _ _ Hlx) as [_ [old_val [Hl Hold]]].
      split.
      + unfold H.assign_local.
        rewrite Hl, (typed_same_shape _ _ _ Htt Hold Hval).
        reflexivity.
      + intro key.
        destruct (String.eqb_spec key slot_name) as [-> | Hneq].
        * exact Hlx.
        * reflexivity.
    - injection Hbind as <-.
      assert (Hl : H.lookup slot_name env = None).
      + destruct (H.lookup slot_name env) as [old_val |] eqn:Hold.
        * destruct (Hdomain_closed _ _ Hold) as [? Hcontra].
          congruence.
        * reflexivity.
      + split.
        * unfold H.assign_local.
          rewrite Hl.
          reflexivity.
        * reflexivity.
  }
  destruct Hpair as [Hasgn Hlg].
  split; [exact Hasgn |].
  split; [exact (StringOps4.assign_local_extends _ _ _ _ Hasgn) |].
  unfold env_ok.
  split; [| split].
  - intros key key_ty Hkey.
    rewrite GoEffects.lookup_update.
    rewrite Hlg in Hkey.
    destruct (String.eqb_spec key slot_name) as [-> | Hneq].
    + injection Hkey as <-.
      split; [exact Htt | exists val; auto].
    + exact (Htyped_bindings key key_ty Hkey).
  - intros key key_val Hkey.
    rewrite GoEffects.lookup_update in Hkey.
    destruct (String.eqb_spec key slot_name) as [-> | Hneq].
    + exists slot_ty.
      rewrite Hlg, String.eqb_refl.
      reflexivity.
    + destruct (Hdomain_closed key key_val Hkey) as [key_ty Hty].
      exists key_ty.
      rewrite Hlg.
      destruct (String.eqb_spec key slot_name); [congruence | exact Hty].
  - intros key key_val Hkey Hkv.
    rewrite GoEffects.lookup_update in Hkv.
    rewrite Hlg in Hkey.
    destruct (String.eqb_spec key slot_name) as [-> | Hneq].
    + injection Hkey as ->.
      discriminate Hni.
    + exact (Hslice_bounds key key_val Hkey Hkv).
Qed.

(**
  [expr_ty_sound] proves that every expression typed by [expr_ty] evaluates cleanly to a
  value of the inferred type under any [env_ok] state.

  Takes [prog] ([E.program]) which is the lowered Go program.
  Takes [ty_env] ([list (string * Memory.mem_type)]) which is the static typing
  environment.
  Takes [env] ([E.env]) which is the runtime environment.
  Takes [heap] ([Memory.heap]) which is the runtime heap.
  Takes [expr] ([E.expr]) which is the typed expression.
  Takes [res_ty] ([Memory.mem_type]) which is the inferred type.
*)
Local Lemma expr_ty_sound prog ty_env env heap expr res_ty :
  expr_ty ty_env expr = Some res_ty ->
  env_ok ty_env env heap ->
  exists val,
    E.eval_expr prog expr env = Some val /\
    Memory.typed res_ty val = true /\
    ty_eqb res_ty res_ty = true.
Proof.
  revert res_ty.
  induction expr; cbn [expr_ty E.eval_expr]; intros res_ty He Hok; try discriminate.
  - unfold val_ty in He.
    repeat match goal with
    | H : (if Memory.typed ?ty _ then _ else _) = Some _ |- _ =>
        destruct (Memory.typed ty _) eqn:?;
        [ injection H as <-;
          eexists;
          repeat split;
          try assumption;
          reflexivity
        |]
    end.
    discriminate.
  - destruct Hok as [Htyped_bindings _].
    destruct (Htyped_bindings _ _ He) as [Htt [val [Hl Hv]]].
    exists val.
    auto.
  - destruct (expr_ty ty_env expr1) as [ty1 |] eqn:He1; try discriminate.
    destruct ty1; try discriminate.
    destruct leaf.
    + destruct (expr_ty ty_env expr2) as [ty2 |] eqn:He2; try discriminate.
      destruct ty2; try discriminate.
      destruct leaf; try discriminate.
      injection He as <-.
      destruct (IHexpr1 _ eq_refl Hok) as [v1 [Hv1 [Ht1 _]]],
               (IHexpr2 _ eq_refl Hok) as [v2 [Hv2 [Ht2 _]]].
      destruct (EntryHeap.typed_int_inv _ Ht1) as [z1 [-> _]],
               (EntryHeap.typed_int_inv _ Ht2) as [z2 [-> _]].
      rewrite Hv1, Hv2.
      destruct operator; cbn [Core.eval_bin option_map];
      eexists; repeat split; try reflexivity;
      apply GoEffectsExt.value_valid_scalar64_ext.
    + destruct (expr_ty ty_env expr2) as [ty2 |] eqn:He2; try discriminate.
      destruct ty2; try discriminate.
      destruct leaf; try discriminate.
      destruct operator; try discriminate.
      injection He as <-.
      destruct (IHexpr1 _ eq_refl Hok) as [v1 [Hv1 [Ht1 _]]],
               (IHexpr2 _ eq_refl Hok) as [v2 [Hv2 [Ht2 _]]].
      destruct (EntryHeap.typed_bool_inv _ Ht1) as [b1 ->],
               (EntryHeap.typed_bool_inv _ Ht2) as [b2 ->].
      rewrite Hv1, Hv2.
      eexists.
      repeat split; reflexivity.
Qed.

(**
  [num_ty_sound] proves that every numeric operation accepted by [num_ty] evaluates to a
  well-typed result under any [env_ok] state.

  Takes [prog] ([E.program]) which is the lowered Go program.
  Takes [ty_env] ([list (string * Memory.mem_type)]) which is the static typing
  environment.
  Takes [env] ([E.env]) which is the runtime environment.
  Takes [heap] ([Memory.heap]) which is the runtime heap.
  Takes [op] ([Numeric.operation]) which is the numeric operator.
  Takes [arg_exprs] ([list E.expr]) which are the operand expressions.
  Takes [res_ty] ([Memory.mem_type]) which is the inferred result type.
*)
Local Lemma num_ty_sound prog ty_env env heap op arg_exprs res_ty :
  num_ty ty_env op arg_exprs = Some res_ty ->
  env_ok ty_env env heap ->
  exists vals val,
    E.eval_values prog arg_exprs env = Some vals /\
    Numeric.eval op vals = Numeric.Result val /\
    Memory.typed res_ty val = true /\
    ty_eqb res_ty res_ty = true.
Proof.
  intros Hnum Hok.
  unfold num_ty in Hnum.
  destruct op, arg_exprs as [| arg1 [| arg2 [| ? ?]]]; try discriminate.
  - destruct (expr_ty ty_env arg1) as [ta |] eqn:Ha; try discriminate.
    destruct ta; try discriminate.
    destruct (expr_ty ty_env arg2) as [tb |] eqn:Hb; try discriminate.
    destruct tb; try discriminate.
    destruct (Words.kind_eqb kind kind0) eqn:Hkind; try discriminate.
    injection Hnum as <-.
    apply Words.kind_eqb_true_iff in Hkind as ->.
    destruct (expr_ty_sound prog _ _ _ _ _ Ha Hok) as [va [Eva [Hva Hkk]]],
             (expr_ty_sound prog _ _ _ _ _ Hb Hok) as [vb [Evb [Hvb _]]].
    destruct (EntryHeap.typed_word_inv _ _ Hva) as [za [-> Hza]],
             (EntryHeap.typed_word_inv _ _ Hvb) as [zb [-> Hzb]].
    eexists _, _.
    repeat split.
    + cbn [E.eval_values].
      rewrite Eva, Evb.
      reflexivity.
    + unfold Numeric.eval, Numeric.lift_word, Operations.eval_binary,
        Operations.compatible, Words.value_validb.
      cbn [ty_eqb Words.value_kind Words.value_integer] in *.
      rewrite Hkk, Hza, Hzb.
      reflexivity.
    + apply typed_of_Z.
    + exact Hkk.
  - destruct (expr_ty ty_env arg1) as [ta |] eqn:Ha; try discriminate.
    destruct ta; try discriminate.
    destruct (expr_ty ty_env arg2) as [tb |] eqn:Hb; try discriminate.
    destruct tb; try discriminate.
    destruct (Words.kind_eqb kind kind0) eqn:Hkind; try discriminate.
    injection Hnum as <-.
    apply Words.kind_eqb_true_iff in Hkind as ->.
    destruct (expr_ty_sound prog _ _ _ _ _ Ha Hok) as [va [Eva [Hva Hkk]]],
             (expr_ty_sound prog _ _ _ _ _ Hb Hok) as [vb [Evb [Hvb _]]].
    destruct (EntryHeap.typed_word_inv _ _ Hva) as [za [-> Hza]],
             (EntryHeap.typed_word_inv _ _ Hvb) as [zb [-> Hzb]].
    eexists _, _.
    repeat split.
    + cbn [E.eval_values].
      rewrite Eva, Evb.
      reflexivity.
    + unfold Numeric.eval, Operations.compare, Operations.compatible, Words.value_validb.
      cbn [ty_eqb Words.value_kind Words.value_integer] in *.
      rewrite Hkk, Hza, Hzb.
      reflexivity.
    + reflexivity.
  - destruct (expr_ty ty_env arg1) as [ta |] eqn:Ha; try discriminate.
    destruct ta; try discriminate.
    + destruct leaf; try discriminate.
      injection Hnum as <-.
      destruct (expr_ty_sound prog _ _ _ _ _ Ha Hok) as [va [Eva [Hva Hkk]]].
      destruct (EntryHeap.typed_int_inv _ Hva) as [z [-> Hz]].
      eexists _, _.
      repeat split.
      * cbn [E.eval_values].
        rewrite Eva.
        reflexivity.
      * unfold Numeric.eval, Numeric.integer, Words.value_validb.
        cbn [Words.value_kind Words.value_integer].
        rewrite Hz.
        reflexivity.
      * destruct kind; [apply GoEffectsExt.value_valid_scalar64_ext | apply typed_of_Z].
      * destruct kind; [reflexivity | apply Words.kind_eqb_true_iff; reflexivity].
    + injection Hnum as <-.
      destruct (expr_ty_sound prog _ _ _ _ _ Ha Hok) as [va [Eva [Hva Hkk]]].
      destruct (EntryHeap.typed_word_inv _ _ Hva) as [z [-> Hz]].
      eexists _, _.
      repeat split.
      * cbn [E.eval_values].
        rewrite Eva.
        reflexivity.
      * unfold Numeric.eval, Numeric.integer, Words.value_validb.
        cbn [Words.value_kind Words.value_integer].
        rewrite Hz.
        reflexivity.
      * destruct kind; [apply GoEffectsExt.value_valid_scalar64_ext | apply typed_of_Z].
      * destruct kind; [reflexivity | apply Words.kind_eqb_true_iff; reflexivity].
Qed.

(**
  [exprs_ty_sound] lifts [expr_ty_sound] to lists of return expressions.

  Takes [prog] ([E.program]) which is the lowered Go program.
  Takes [ty_env] ([list (string * Memory.mem_type)]) which is the typing environment.
  Takes [env] ([E.env]) which is the runtime environment.
  Takes [heap] ([Memory.heap]) which is the runtime heap.
  Takes [exprs] ([list E.expr]) which are the checked expressions.
  Takes [tys] ([list Memory.mem_type]) which are the expected types.
*)
Local Lemma exprs_ty_sound prog ty_env env heap exprs tys :
  exprs_ty ty_env exprs tys = true ->
  env_ok ty_env env heap ->
  exists vals, E.eval_values prog exprs env = Some vals /\ H.values_match vals tys = true.
Proof.
  revert tys.
  induction exprs; intros [| head_ty tail_tys] Hexprs Hok; cbn in *; try discriminate.
  - exists [].
    auto.
  - destruct (expr_ty ty_env a) as [inferred_ty |] eqn:Ha; try discriminate.
    apply andb_prop in Hexprs as [Heq Hrest].
    apply ty_eqb_eq in Heq as ->.
    destruct (expr_ty_sound prog _ _ _ _ _ Ha Hok) as [val [Eval [Hv _]]],
             (IHexprs _ Hrest Hok) as [vals [Evals Hvals]].
    exists (val :: vals).
    change (H.values_match (val :: vals) (head_ty :: tail_tys))
      with (Memory.typed head_ty val && H.values_match vals tail_tys).
    rewrite Eval, Evals, Hv, Hvals.
    auto.
Qed.

(**
  [env_eqb_lookup] shows that [env_eqb] preserves every lookup from [left_env] in
  [right_env].

  Takes [left_env] and [right_env] ([list (string * Memory.mem_type)]) which are the two
  typing environments.
*)
Local Lemma env_eqb_lookup left_env right_env :
  env_eqb left_env right_env = true ->
  forall slot_name slot_ty,
    H.lookup slot_name left_env = Some slot_ty ->
    H.lookup slot_name right_env = Some slot_ty.
Proof.
  intros Hleft_right slot_name slot_ty Hlookup.
  unfold env_eqb in Hleft_right.
  apply andb_prop in Hleft_right as [_ Hleft_right].
  assert (Hin : In (slot_name, slot_ty) left_env).
  - clear -Hlookup.
    induction left_env as [| [other_name other_ty] rest IH]; cbn in *.
    + discriminate.
    + destruct (String.eqb_spec slot_name other_name) as [-> | Hneq].
      * injection Hlookup as <-.
        left.
        reflexivity.
      * right.
        exact (IH Hlookup).
  - pose proof (proj1 (forallb_forall _ _) Hleft_right _ Hin) as Hk.
    cbn in Hk.
    destruct (H.lookup slot_name right_env) as [other_ty |] eqn:Hright_lookup.
    + rewrite (ty_eqb_eq _ _ Hk).
      reflexivity.
    + discriminate.
Qed.

(**
  [env_eqb_ok] transports [env_ok] between mutually equivalent typing environments.

  Takes [left_env] and [right_env] ([list (string * Memory.mem_type)]) which are the
  mutually equivalent typing environments.
  Takes [env] ([E.env]) which is the runtime environment.
  Takes [heap] ([Memory.heap]) which is the runtime heap.
*)
Local Lemma env_eqb_ok left_env right_env env heap :
  env_eqb left_env right_env = true ->
  env_eqb right_env left_env = true ->
  env_ok right_env env heap ->
  env_ok left_env env heap.
Proof.
  intros Hleft_right Hright_left (Htyped_bindings & Hdomain_closed & Hslice_bounds).
  unfold env_ok.
  split; [| split].
  - intros slot_name slot_ty Hlookup.
    exact (Htyped_bindings slot_name slot_ty
             (env_eqb_lookup _ _ Hleft_right slot_name slot_ty Hlookup)).
  - intros slot_name val Hlookup.
    destruct (Hdomain_closed slot_name val Hlookup) as [slot_ty Hty].
    exists slot_ty.
    exact (env_eqb_lookup _ _ Hright_left slot_name slot_ty Hty).
  - intros slot_name val Hlookup Hval.
    exact (Hslice_bounds slot_name val
             (env_eqb_lookup _ _ Hleft_right slot_name _ Hlookup) Hval).
Qed.

(**
  [wp_check_stmt] proves soundness of [check_stmt] with respect to level-5 weakest
  preconditions (with panic obligation [True]).

  Takes [prog] ([E.program]) which is the lowered Go program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee specifications.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [ret_tys] ([list Memory.mem_type]) which are the expected return types.
  Takes [stmt] ([E.stmt]) which is the checked statement.
*)
Local Lemma wp_check_stmt prog specs strict invs ret_tys stmt :
  forall ty_env opt_env post ret_post env heap,
    check_stmt prog ret_tys ty_env stmt = Some opt_env ->
    env_ok ty_env env heap ->
    (forall vals, H.values_match vals ret_tys = true -> ret_post vals heap) ->
    post_ok opt_env post heap ->
    GoEffectsExt.wp prog specs True strict 5 invs stmt post ret_post env heap.
Proof.
  induction stmt;
  intros ty_env opt_env post ret_post env heap Hcheck Hok Hret Hpost;
  cbn [check_stmt GoEffectsExt.wp] in *;
  try discriminate.
  - injection Hcheck as <-.
    exact (Hpost _ Hok).
  - destruct (expr_ty ty_env rhs) as [slot_ty |] eqn:Hr; try discriminate.
    destruct (bind_ty ty_env name slot_ty) as [next_ty_env |] eqn:Hb; try discriminate.
    injection Hcheck as <-.
    destruct (expr_ty_sound prog _ _ _ _ _ Hr Hok) as [val [Eval [Hv Htt]]].
    destruct (assign_env_ok _ _ _ _ _ _ _ Hb Htt Hv Hok) as [_ [Hasgn Hok']].
    unfold GoEffectsExt.prim4, GoEffectsExt.hexec, StringOps4.heap_execute,
      StringOps4.write_register, E.lower_expr.
    cbn [Nat.leb].
    rewrite Eval.
    cbn [StringOps4.H.eval_expr].
    rewrite Hasgn.
    exact (Hpost _ Hok').
  - destruct (check_stmt prog ret_tys ty_env stmt1) as [[mid_ty_env |] |] eqn:Hc1;
    try discriminate.
    + apply (IHstmt1 _ _ _ _ _ _ Hc1 Hok Hret).
      intros mid_env Hok1.
      exact (IHstmt2 _ _ _ _ _ _ Hcheck Hok1 Hret Hpost).
    + injection Hcheck as <-.
      exact (IHstmt1 _ _ _ _ _ _ Hc1 Hok Hret I).
  - destruct (expr_ty ty_env condition) as [cond_ty |] eqn:Hec; try discriminate.
    destruct cond_ty; try discriminate.
    destruct leaf; try discriminate.
    destruct (expr_ty_sound prog _ _ _ _ _ Hec Hok) as [vcond [Evc [Hvc _]]].
    destruct (EntryHeap.typed_bool_inv _ Hvc) as [flag ->].
    rewrite Evc.
    destruct (check_stmt prog ret_tys ty_env stmt1) as [[then_env |] |] eqn:Ha;
      try discriminate.
    destruct (check_stmt prog ret_tys ty_env stmt2) as [[else_env |] |] eqn:Hb;
      try discriminate.
    + destruct (env_eqb then_env else_env) eqn:Hab;
      destruct (env_eqb else_env then_env) eqn:Hba;
      try discriminate.
      injection Hcheck as <-.
      destruct flag.
      * exact (IHstmt1 _ _ _ _ _ _ Ha Hok Hret Hpost).
      * apply (IHstmt2 _ _ _ _ _ _ Hb Hok Hret).
        intros next_env Hgb.
        exact (Hpost _ (env_eqb_ok _ _ _ _ Hab Hba Hgb)).
    + injection Hcheck as <-.
      destruct flag.
      * exact (IHstmt1 _ _ _ _ _ _ Ha Hok Hret Hpost).
      * exact (IHstmt2 _ _ _ _ _ _ Hb Hok Hret I).
    + destruct (check_stmt prog ret_tys ty_env stmt2) as [[else_env |] |] eqn:Hb;
        try discriminate.
      * injection Hcheck as <-.
        destruct flag.
        -- exact (IHstmt1 _ _ _ _ _ _ Ha Hok Hret I).
        -- exact (IHstmt2 _ _ _ _ _ _ Hb Hok Hret Hpost).
      * injection Hcheck as <-.
        destruct flag.
        -- exact (IHstmt1 _ _ _ _ _ _ Ha Hok Hret I).
        -- exact (IHstmt2 _ _ _ _ _ _ Hb Hok Hret I).
  - destruct (exprs_ty ty_env results ret_tys) eqn:Hr; try discriminate.
    destruct (exprs_ty_sound prog _ _ _ _ _ Hr Hok) as [vals [Evals Hvals]].
    rewrite Evals.
    exact (Hret _ Hvals).
  - destruct destinations as [| dest [| ? ?]]; try discriminate.
    destruct (SliceOps.slice_call prog code_id) as [slice_op |] eqn:Ho; try discriminate.
    destruct slice_op;
      try discriminate;
      destruct Hok as [Htyped_bindings [Hdomain_closed Hslice_bounds]].
    + destruct arguments as [| arg1 [| ? ?]]; try discriminate;
      destruct arg1; try discriminate.
      destruct (H.lookup name ty_env) as [ts |] eqn:Hs; try discriminate.
      destruct ts; try discriminate.
      destruct (bind_ty ty_env dest (Memory.Scalar Core.TInt)) as [next_ty_env |] eqn:Hb;
        try discriminate.
      injection Hcheck as <-.
      destruct (Htyped_bindings _ _ Hs) as [_ [vs [Hvs _]]].
      destruct (Hslice_bounds _ _ Hs Hvs) as [_ Hlt].
      cbn [E.eval_values E.eval_expr].
      rewrite Hvs.
      unfold GoEffectsExt.swp5, GoEffectsExt.w_results.
      intro.
      cbn [SliceOps.eval Nat.leb StringOps4.assign_results].
      assert (Ht :
        Memory.typed (Memory.Scalar Core.TInt)
          (SliceOps.vint (Z.of_nat (SliceOps.len (SliceOps.hdr_raw vs)))) = true) by
        (apply GoEffectsExt.scalar_valid_int64_ext; unfold Core.int64_half in *; lia).
      destruct (assign_env_ok _ _ _ _ _ _ _ Hb eq_refl Ht
                  (conj Htyped_bindings (conj Hdomain_closed Hslice_bounds)))
        as [_ [Hasgn Hok']].
      rewrite Hasgn.
      exact (Hpost _ Hok').
    + destruct arguments as [| arg1 [| arg2 [| ? ?]]]; try discriminate;
      destruct arg1; try discriminate;
      destruct arg2; try discriminate.
      destruct (H.lookup name ty_env) as [ts |] eqn:Hs; try discriminate.
      destruct ts; try discriminate.
      destruct (H.lookup name0 ty_env) as [ti |] eqn:Hi; try discriminate.
      destruct ti; try discriminate.
      destruct leaf; try discriminate.
      destruct (bind_ty ty_env dest (Memory.Scalar Core.TInt)) as [next_ty_env |] eqn:Hb;
        try discriminate.
      injection Hcheck as <-.
      destruct (Htyped_bindings _ _ Hs) as [_ [vs [Hvs _]]],
               (Htyped_bindings _ _ Hi) as [_ [vi [Hvi Hti]]].
      destruct (EntryHeap.typed_int_inv _ Hti) as [idx [-> _]],
               (Hslice_bounds _ _ Hs Hvs) as [Hin _].
      cbn [E.eval_values E.eval_expr].
      rewrite Hvs, Hvi.
      unfold GoEffectsExt.swp5.
      intro.
      cbn [SliceOps.eval].
      destruct (SliceOps.in_range idx (SliceOps.len (SliceOps.hdr_raw vs)));
        [| exact I].
      assert (Hr :
        0 <= nth (SliceOps.off (SliceOps.hdr_raw vs) + Z.to_nat idx)
               (SliceOps.contents heap (SliceOps.blk (SliceOps.hdr_raw vs))) 0 <
          4294967296) by (apply SliceOps.elems_in_nth; [lia | exact Hin]).
      assert (Ht :
        Memory.typed (Memory.Scalar Core.TInt)
          (SliceOps.vint
            (nth (SliceOps.off (SliceOps.hdr_raw vs) + Z.to_nat idx)
               (SliceOps.contents heap (SliceOps.blk (SliceOps.hdr_raw vs))) 0)) =
          true) by (apply GoEffectsExt.scalar_valid_int64_ext; unfold Core.int64_half; lia).
      unfold GoEffectsExt.w_results.
      cbn [Nat.leb StringOps4.assign_results].
      destruct (assign_env_ok _ _ _ _ _ _ _ Hb eq_refl Ht
                  (conj Htyped_bindings (conj Hdomain_closed Hslice_bounds)))
        as [_ [Hasgn Hok']].
      rewrite Hasgn.
      exact (Hpost _ Hok').
  - destruct (num_ty ty_env operator arguments) as [res_ty |] eqn:Hn; try discriminate.
    destruct (bind_ty ty_env destination res_ty) as [next_ty_env |] eqn:Hb;
      try discriminate.
    injection Hcheck as <-.
    destruct (num_ty_sound prog _ _ _ _ _ _ Hn Hok) as [vals [val [Evals [Hev [Hv Htt]]]]].
    destruct (assign_env_ok _ _ _ _ _ _ _ Hb Htt Hv Hok) as [Hasgn [_ Hok']].
    rewrite Evals, Hev, Hasgn.
    exact (Hpost _ Hok').
Qed.

(**
  [own_step] characterises [#slice.own] on a [uint32]-bounded slice, preserving all
  existing [uint32]-bounded blocks on the heap.

  Takes [gen] ([SliceOps.gen]) which is the fresh-block generator token.
  Takes [slice_val] ([Memory.mem_value]) which is the entry slice value.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Lemma own_step gen slice_val heap :
  SliceOps.hin heap slice_val 0 4294967296 ->
  exists owned_val next_heap,
    SliceOps.eval gen SliceOps.Own [slice_val] heap =
      SliceOps.Values [owned_val] next_heap /\
    Memory.typed Memory.Interface owned_val = true /\
    (forall blk off len cap,
      SliceOps.hdr_opt slice_val = Some (blk, off, len, cap) ->
      SliceOps.len (SliceOps.hdr_raw owned_val) = len) /\
    (SliceOps.hdr_opt slice_val = None ->
      slice_val = Memory.InterfaceValue None ->
      SliceOps.len (SliceOps.hdr_raw owned_val) = 0%nat) /\
    SliceOps.elems_in 0 4294967296
      (SliceOps.contents next_heap (SliceOps.blk (SliceOps.hdr_raw owned_val))) /\
    (forall blk,
      SliceOps.elems_in 0 4294967296 (SliceOps.contents heap blk) ->
      SliceOps.elems_in 0 4294967296 (SliceOps.contents next_heap blk)).
Proof.
  intros Hin.
  unfold SliceOps.eval, SliceOps.hin in *.
  destruct (SliceOps.hdr_opt slice_val) as [[[[blk off] len] cap] |] eqn:Hhdr.
  - eexists (SliceOps.value_of _), heap.
    repeat split;
    try reflexivity;
    try apply SliceOps.value_of_typed;
    try congruence;
    auto.
    intros ? ? ? ? [= _ _ <- _].
    reflexivity.
  - eexists (SliceOps.value_of _),
      (heap ++ [SliceOps.block (SliceOps.arg_backing slice_val)])%list.
    repeat split;
    try reflexivity;
    try apply SliceOps.value_of_typed;
    try congruence.
    + intros _ ->.
      reflexivity.
    + change (SliceOps.blk (SliceOps.hdr_raw _)) with (Some (List.length heap)).
      rewrite SliceOps.contents_block_at.
      exact Hin.
    + intros [blk |] Hblock_elems; [| reflexivity].
      destruct (Nat.lt_trichotomy blk (List.length heap)) as [Hlt | [-> | Hgt]].
      * rewrite SliceOps.contents_app_lt by exact Hlt.
        exact Hblock_elems.
      * rewrite SliceOps.contents_block_at.
        exact Hin.
      * replace blk with (List.length heap + (blk - List.length heap))%nat by lia.
        rewrite SliceOps.contents_app_past.
        destruct (blk - List.length heap)%nat as [| [| rem]] eqn:Hd.
        -- lia.
        -- reflexivity.
        -- reflexivity.
Qed.

(**
  [assign4_lookup] describes register lookups after a successful
  [StringOps4.assign_local].

  Takes [slot_name] ([string]) which is the assigned register.
  Takes [val] ([Memory.mem_value]) which is the assigned value.
  Takes [env] and [next_env] ([E.env]) which are the before and after environments.
  Takes [key] ([string]) which is the queried register name.
*)
Local Lemma assign4_lookup slot_name val env next_env key :
  StringOps4.assign_local slot_name val env = Some next_env ->
  H.lookup key next_env =
    if String.eqb key slot_name then Some val else H.lookup key env.
Proof.
  unfold StringOps4.assign_local.
  intros Hasgn.
  destruct (H.lookup slot_name env).
  - destruct (StringOps4.H.same_shape _ _ || StringOps4.reassignable _ _);
      try discriminate Hasgn.
    injection Hasgn as <-.
    rewrite GoEffects.lookup_update.
    reflexivity.
  - injection Hasgn as <-.
    rewrite GoEffects.lookup_update.
    reflexivity.
Qed.

(**
  [keeps_lookup] shows that writing to [slot_name] leaves every register in [keys]
  unchanged when [slot_name] is absent from [keys].

  Takes [keys] ([list string]) which are the protected register names.
  Takes [slot_name] ([string]) which is the assigned register.
  Takes [val] ([Memory.mem_value]) which is the written value.
  Takes [env] and [next_env] ([E.env]) which are the before and after environments.
  Takes [key] ([string]) which is a member of [keys].
*)
Local Lemma keeps_lookup keys slot_name val env next_env key :
  forallb (fun k => negb (String.eqb k slot_name)) keys = true ->
  StringOps4.assign_local slot_name val env = Some next_env ->
  In key keys ->
  H.lookup key next_env = H.lookup key env.
Proof.
  intros Hnt Hasgn Hin.
  rewrite (assign4_lookup _ _ _ _ key Hasgn).
  apply (proj1 (forallb_forall _ _) Hnt) in Hin.
  destruct (String.eqb key slot_name); [discriminate | reflexivity].
Qed.

(**
  [twp_no_touch] proves that any statement accepted by [no_touch prog keys] terminates
  cleanly and preserves all registers in [keys].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [keys] ([list string]) which are the protected register names.
  Takes [stmt] ([E.stmt]) which is the statement to verify.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [env] ([E.env]) which is the entry environment.
  Takes [heap] ([Memory.heap]) which is the entry heap.
*)
Local Lemma twp_no_touch prog specs ranks level bound invs meas keys stmt post env heap :
  no_touch prog keys stmt = true ->
  (forall next_env next_heap,
    (forall key, In key keys -> H.lookup key next_env = H.lookup key env) ->
    GoEffects.on_normal post next_env next_heap) ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    stmt post (fun _ _ => True) env heap.
Proof.
  revert post env heap.
  induction stmt;
  cbn [no_touch GoEffectsTotal.twp];
  intros post env heap Hnt Hkeep;
  try discriminate.
  - apply Hkeep.
    intros.
    reflexivity.
  - unfold GoEffectsExt.prim4, GoEffectsExt.hexec, GoEffectsTotal.top_level,
      StringOps4.heap_execute, StringOps4.write_register.
    cbn [Nat.leb].
    match goal with
    | |- context [StringOps4.H.eval_expr ?expr env] =>
        destruct (StringOps4.H.eval_expr expr env); [| exact I]
    end.
    match goal with
    | |- context [StringOps4.assign_local ?nm ?val env] =>
        destruct (StringOps4.assign_local nm val env) as [next_env |] eqn:Hasgn;
        try exact I;
        apply Hkeep;
        intros key Hin;
        exact (keeps_lookup _ _ _ _ _ _ Hnt Hasgn Hin)
    end.
  - apply andb_prop in Hnt as [Ha Hb].
    apply (IHstmt1 _ _ _ Ha).
    intros mid_env mid_heap Hfirst_keep.
    apply (IHstmt2 _ _ _ Hb).
    intros next_env next_heap Hsecond_keep.
    apply Hkeep.
    intros key Hin.
    rewrite (Hsecond_keep key Hin), (Hfirst_keep key Hin).
    reflexivity.
  - apply andb_prop in Hnt as [Ha Hb].
    repeat match goal with
    | |- match ?scrut with _ => _ end => destruct scrut; try exact I
    end.
    + exact (IHstmt1 _ _ _ Ha Hkeep).
    + exact (IHstmt2 _ _ _ Hb Hkeep).
  - match goal with
    | |- match ?scrut with _ => _ end => destruct scrut; exact I
    end.
  - match type of Hnt with
    | context [match ?ls with _ => _ end] =>
        destruct ls as [| slot_name [| ? ?]]; try discriminate
    end.
    match goal with
    | |- match SliceOps.slice_call prog ?id with _ => _ end =>
        destruct (SliceOps.slice_call prog id) as [slice_op |]; try discriminate
    end.
    match goal with
    | |- match E.eval_values prog ?arg_exprs env with _ => _ end =>
        destruct (E.eval_values prog arg_exprs env) as [vals |]; [| exact I]
    end.
    unfold GoEffectsExt.swp5.
    intro.
    match goal with
    | |- match SliceOps.eval ?gen ?op ?vals heap with _ => _ end =>
        destruct (SliceOps.eval gen op vals heap) as [[| val [| ? ?]] next_heap | |]
    end;
    unfold GoEffectsExt.w_results, GoEffectsTotal.top_level;
    cbn [Nat.leb StringOps4.assign_results];
    try exact I;
    match goal with
    | |- context [StringOps4.assign_local ?nm ?val env] =>
        destruct (StringOps4.assign_local nm val env) as [next_env |] eqn:Hasgn;
        try exact I;
        apply Hkeep;
        intros key Hin;
        exact (keeps_lookup _ _ _ _ _ _ Hnt Hasgn Hin)
    end.
  - match goal with
    | |- match E.eval_values prog ?arg_exprs env with _ => _ end =>
        destruct (E.eval_values prog arg_exprs env) as [vals |]; [| exact I]
    end.
    match goal with
    | |- match Numeric.eval ?op ?vals with _ => _ end =>
        destruct (Numeric.eval op vals); try exact I
    end.
    match goal with
    | |- context [H.assign_local ?nm ?val env] =>
        destruct (H.assign_local nm val env) as [next_env |] eqn:Hasgn; [| exact I];
        apply Hkeep;
        intros key Hin;
        exact (keeps_lookup _ _ _ _ _ _ Hnt
                 (StringOps4.assign_local_extends _ _ _ _ Hasgn) Hin)
    end.
Qed.

(**
  [twp_inc] advances the loop counter increment [index = index + 1] under total weakest
  preconditions.

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [idx] ([Z]) which is the current value of ["index"].
*)
Local Lemma twp_inc prog specs ranks level bound invs meas post ret_post env heap idx :
  H.lookup "index" env = Some (Memory.Leaf (Core.VInt idx)) ->
  GoEffects.on_normal post
    (H.update "index" (Memory.Leaf (Core.VInt (Core.normalize64 (idx + 1)))) env)
    heap ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HAssign "index"
      (E.EBinary Core.BAdd (E.ERegister "index") (E.EValue (Memory.Leaf (Core.VInt 1)))))
    post ret_post env heap.
Proof.
  intros Hidx Hpost.
  cbn [GoEffectsTotal.twp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, GoEffectsTotal.top_level,
    StringOps4.heap_execute, StringOps4.write_register, E.lower_expr.
  cbn [Nat.leb E.eval_expr].
  rewrite Hidx.
  cbn [Core.eval_bin option_map StringOps4.H.eval_expr].
  unfold StringOps4.assign_local.
  rewrite Hidx.
  exact Hpost.
Qed.

(**
  [wp_hseq_check] steps a checked prefix statement inside a sequence under [wp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [ret_tys] ([list Memory.mem_type]) which are the expected return types.
  Takes [stmt1] and [stmt2] ([E.stmt]) which are the prefix and continuation.
  Takes [ty_env] and [next_ty_env] ([list (string * Memory.mem_type)]) which are the
  before and after typing environments.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the entry environment.
  Takes [heap] ([Memory.heap]) which is the entry heap.
*)
Local Lemma wp_hseq_check prog specs strict invs ret_tys stmt1 stmt2
    ty_env next_ty_env post ret_post env heap :
  check_stmt prog ret_tys ty_env stmt1 = Some (Some next_ty_env) ->
  env_ok ty_env env heap ->
  (forall vals, H.values_match vals ret_tys = true -> ret_post vals heap) ->
  (forall next_env,
    env_ok next_ty_env next_env heap ->
    GoEffectsExt.wp prog specs True strict 5 invs stmt2 post ret_post next_env heap) ->
  GoEffectsExt.wp prog specs True strict 5 invs (E.HSeq stmt1 stmt2) post ret_post env heap.
Proof.
  intros Hcheck Hok Hret Hpost.
  cbn [GoEffectsExt.wp].
  eapply wp_check_stmt; [exact Hcheck | exact Hok | exact Hret | exact Hpost].
Qed.

(**
  [wp_hseq_own] steps an in-place [#slice.own] call at the head of a sequence under
  [wp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [slot_name] ([string]) which is the destination register.
  Takes [fn_id] ([string]) which is the intrinsic identifier.
  Takes [arg_exprs] ([list E.expr]) which are the argument expressions.
  Takes [rest] ([E.stmt]) which is the continuation statement.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [slice_val] ([Memory.mem_value]) which is the evaluated slice argument.
*)
Local Lemma wp_hseq_own prog specs strict invs slot_name fn_id arg_exprs rest
    post ret_post env heap slice_val :
  SliceOps.slice_call prog fn_id = Some SliceOps.Own ->
  E.eval_values prog arg_exprs env = Some [slice_val] ->
  SliceOps.hin heap slice_val 0 4294967296 ->
  Memory.typed Memory.Interface slice_val = true ->
  H.lookup slot_name env = Some slice_val ->
  (forall owned_val next_heap,
    Memory.typed Memory.Interface owned_val = true ->
    (forall blk off len cap,
      SliceOps.hdr_opt slice_val = Some (blk, off, len, cap) ->
      SliceOps.len (SliceOps.hdr_raw owned_val) = len) ->
    (SliceOps.hdr_opt slice_val = None ->
      slice_val = Memory.InterfaceValue None ->
      SliceOps.len (SliceOps.hdr_raw owned_val) = 0%nat) ->
    SliceOps.elems_in 0 4294967296
      (SliceOps.contents next_heap (SliceOps.blk (SliceOps.hdr_raw owned_val))) ->
    (forall blk,
      SliceOps.elems_in 0 4294967296 (SliceOps.contents heap blk) ->
      SliceOps.elems_in 0 4294967296 (SliceOps.contents next_heap blk)) ->
    GoEffectsExt.wp prog specs True strict 5 invs rest post ret_post
      (H.update slot_name owned_val env) next_heap) ->
  GoEffectsExt.wp prog specs True strict 5 invs
    (E.HSeq (E.HCall [slot_name] fn_id arg_exprs) rest) post ret_post env heap.
Proof.
  intros Ho Hv Hin Htv Hlu Hcont.
  cbn [GoEffectsExt.wp].
  rewrite Ho, Hv.
  unfold GoEffectsExt.swp5.
  intro gen.
  destruct (own_step gen slice_val heap Hin)
    as (owned_val & next_heap & -> & Htv' & Hlen & Hnil & Hin' & Hpres).
  unfold GoEffectsExt.w_results.
  cbn [Nat.leb StringOps4.assign_results].
  unfold StringOps4.assign_local.
  rewrite Hlu, (typed_same_shape Memory.Interface slice_val owned_val eq_refl Htv Htv').
  exact (Hcont owned_val next_heap Htv' Hlen Hnil Hin' Hpres).
Qed.

(**
  [wp_hseq_len] steps a fresh [#slice.len] call at the head of a sequence under [wp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [slot_name] ([string]) which is the fresh destination register.
  Takes [fn_id] ([string]) which is the intrinsic identifier.
  Takes [arg_exprs] ([list E.expr]) which are the argument expressions.
  Takes [rest] ([E.stmt]) which is the continuation statement.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [slice_val] ([Memory.mem_value]) which is the evaluated slice argument.
*)
Local Lemma wp_hseq_len prog specs strict invs slot_name fn_id arg_exprs rest
    post ret_post env heap slice_val :
  SliceOps.slice_call prog fn_id = Some SliceOps.Len ->
  E.eval_values prog arg_exprs env = Some [slice_val] ->
  H.lookup slot_name env = None ->
  GoEffectsExt.wp prog specs True strict 5 invs rest post ret_post
    (H.update slot_name
      (SliceOps.vint (Z.of_nat (SliceOps.len (SliceOps.hdr_raw slice_val)))) env)
    heap ->
  GoEffectsExt.wp prog specs True strict 5 invs
    (E.HSeq (E.HCall [slot_name] fn_id arg_exprs) rest) post ret_post env heap.
Proof.
  intros Ho Hv Hlu Hcont.
  cbn [GoEffectsExt.wp].
  rewrite Ho, Hv.
  unfold GoEffectsExt.swp5.
  intro.
  cbn [SliceOps.eval].
  unfold GoEffectsExt.w_results.
  cbn [Nat.leb StringOps4.assign_results].
  unfold StringOps4.assign_local.
  rewrite Hlu.
  exact Hcont.
Qed.

(**
  [wp_hseq_if] splits a conditional at the head of a sequence under [wp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [cond] ([E.expr]) which is the branch condition.
  Takes [then_stmt] and [else_stmt] ([E.stmt]) which are the branch bodies.
  Takes [rest] ([E.stmt]) which is the continuation statement.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [flag] ([bool]) which is the evaluated boolean condition.
*)
Local Lemma wp_hseq_if prog specs strict invs cond then_stmt else_stmt rest
    post ret_post env heap flag :
  E.eval_expr prog cond env = Some (Memory.Leaf (Core.VBool flag)) ->
  (flag = true ->
    GoEffectsExt.wp prog specs True strict 5 invs
      (E.HSeq then_stmt rest) post ret_post env heap) ->
  (flag = false ->
    GoEffectsExt.wp prog specs True strict 5 invs
      (E.HSeq else_stmt rest) post ret_post env heap) ->
  GoEffectsExt.wp prog specs True strict 5 invs
    (E.HSeq (E.HIf cond then_stmt else_stmt) rest) post ret_post env heap.
Proof.
  intros Hc Ht Hf.
  cbn [GoEffectsExt.wp].
  rewrite Hc.
  destruct flag; [exact (Ht eq_refl) | exact (Hf eq_refl)].
Qed.

(**
  [wp_hif] splits a standalone conditional statement under [wp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [cond] ([E.expr]) which is the branch condition.
  Takes [then_stmt] and [else_stmt] ([E.stmt]) which are the branch bodies.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [flag] ([bool]) which is the evaluated boolean condition.
*)
Local Lemma wp_hif prog specs strict invs cond then_stmt else_stmt
    post ret_post env heap flag :
  E.eval_expr prog cond env = Some (Memory.Leaf (Core.VBool flag)) ->
  (flag = true ->
    GoEffectsExt.wp prog specs True strict 5 invs then_stmt post ret_post env heap) ->
  (flag = false ->
    GoEffectsExt.wp prog specs True strict 5 invs else_stmt post ret_post env heap) ->
  GoEffectsExt.wp prog specs True strict 5 invs
    (E.HIf cond then_stmt else_stmt) post ret_post env heap.
Proof.
  intros Hc Ht Hf.
  cbn [GoEffectsExt.wp].
  rewrite Hc.
  destruct flag; [exact (Ht eq_refl) | exact (Hf eq_refl)].
Qed.

(**
  [wp_hseq_ret] closes a return statement at the head of a sequence under [wp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [ret_exprs] ([list E.expr]) which are the returned expressions.
  Takes [rest] ([E.stmt]) which is the unreachable continuation.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [vals] ([list Memory.mem_value]) which are the evaluated results.
*)
Local Lemma wp_hseq_ret prog specs strict invs ret_exprs rest post ret_post env heap vals :
  E.eval_values prog ret_exprs env = Some vals ->
  ret_post vals heap ->
  GoEffectsExt.wp prog specs True strict 5 invs
    (E.HSeq (E.HReturn ret_exprs) rest) post ret_post env heap.
Proof.
  intros Hv Hr.
  cbn [GoEffectsExt.wp].
  rewrite Hv.
  exact Hr.
Qed.

(**
  [wp_hseq_skip] eliminates a leading [E.HSkip] in a sequence under [wp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [rest] ([E.stmt]) which is the continuation statement.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Lemma wp_hseq_skip prog specs strict invs rest post ret_post env heap :
  GoEffectsExt.wp prog specs True strict 5 invs rest post ret_post env heap ->
  GoEffectsExt.wp prog specs True strict 5 invs (E.HSeq E.HSkip rest) post ret_post env heap.
Proof.
  exact id.
Qed.

(**
  [wp_hbreak] reduces an [E.HBreak] statement to the break continuation of [post].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Lemma wp_hbreak prog specs strict invs post ret_post env heap :
  GoEffects.on_break post env heap ->
  GoEffectsExt.wp prog specs True strict 5 invs E.HBreak post ret_post env heap.
Proof.
  exact id.
Qed.

(**
  [wp_hseq_for] unfolds a [for] loop at the head of a sequence using invariant
  [inv_pred].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [cond] ([E.expr]) which is the loop guard.
  Takes [loop_body] and [post_stmt] ([E.stmt]) which are the loop body and step.
  Takes [rest] ([E.stmt]) which is the continuation after the loop.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the entry environment.
  Takes [heap] ([Memory.heap]) which is the entry heap.
  Takes [inv_pred] ([E.env -> Memory.heap -> Prop]) which is the looked-up loop
  invariant.
*)
Local Lemma wp_hseq_for prog specs strict invs cond loop_body post_stmt rest
    post ret_post env heap inv_pred :
  GoEffects.inv_lookup invs (E.HFor cond loop_body post_stmt) = inv_pred ->
  inv_pred env heap ->
  (forall loop_env loop_heap,
    inv_pred loop_env loop_heap ->
    GoEffects.agree (GoEffects.assigned (E.HFor cond loop_body post_stmt)) env loop_env ->
    match E.eval_expr prog cond loop_env with
    | Some (Memory.Leaf (Core.VBool true)) =>
        GoEffectsExt.wp prog specs True strict 5 invs loop_body
          (GoEffects.Posts
            (GoEffectsExt.wp prog specs True strict 5 invs post_stmt
              (GoEffects.Posts inv_pred
                (GoEffectsExt.wp prog specs True strict 5 invs rest post ret_post)
                (fun _ _ => False))
              ret_post)
            (GoEffectsExt.wp prog specs True strict 5 invs rest post ret_post)
            (GoEffectsExt.wp prog specs True strict 5 invs post_stmt
              (GoEffects.Posts inv_pred
                (GoEffectsExt.wp prog specs True strict 5 invs rest post ret_post)
                (fun _ _ => False))
              ret_post))
          ret_post loop_env loop_heap
    | Some (Memory.Leaf (Core.VBool false)) =>
        GoEffectsExt.wp prog specs True strict 5 invs rest post ret_post loop_env loop_heap
    | _ => GoEffects.stuck strict
    end) ->
  GoEffectsExt.wp prog specs True strict 5 invs
    (E.HSeq (E.HFor cond loop_body post_stmt) rest) post ret_post env heap.
Proof.
  intros Hinv Hinit Hstep.
  cbn [GoEffectsExt.wp].
  rewrite Hinv.
  exact (conj Hinit Hstep).
Qed.

(**
  [wp_hseq_call] steps a non-intrinsic function call at the head of a sequence under
  [wp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [strict] ([bool]) which controls stuckness strictness.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [dests] ([list string]) which are the destination registers.
  Takes [fn_id] ([string]) which is the callee identifier.
  Takes [arg_exprs] ([list E.expr]) which are the argument expressions.
  Takes [rest] ([E.stmt]) which is the continuation statement.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the caller environment.
  Takes [heap] ([Memory.heap]) which is the caller heap.
  Takes [vals] ([list Memory.mem_value]) which are the evaluated arguments.
  Takes [callee_fn] ([E.function]) which is the resolved callee.
  Takes [callee_env] ([E.env]) which is the prepared callee environment.
*)
Local Lemma wp_hseq_call prog specs strict invs dests fn_id arg_exprs rest
    post ret_post env heap vals callee_fn callee_env :
  SliceOps.slice_call prog fn_id = None ->
  StringOps3.string_call prog fn_id = None ->
  StringOps2.string_call prog fn_id = None ->
  StringOps.string_call prog fn_id = None ->
  E.eval_values prog arg_exprs env = Some vals ->
  E.prepare_function prog fn_id [] vals = inl (callee_fn, callee_env) ->
  GoEffects.arity strict dests (E.function_results callee_fn)
    (GoEffects.spec_pre (specs fn_id) callee_env heap /\
     forall rets next_heap,
       GoEffects.spec_post (specs fn_id) callee_env heap rets next_heap ->
       GoEffects.ret_hyp strict (E.function_results callee_fn) rets
         (match GoEffectsExt.w_results 5 dests rets env with
          | Some next_env =>
              GoEffectsExt.wp prog specs True strict 5 invs rest post ret_post
                next_env next_heap
          | None => GoEffects.stuck strict
          end)) ->
  GoEffectsExt.wp prog specs True strict 5 invs
    (E.HSeq (E.HCall dests fn_id arg_exprs) rest) post ret_post env heap.
Proof.
  intros Hslice Hstr_three Hstr_two Hstr_one Hv Hp Hw.
  cbn [GoEffectsExt.wp].
  rewrite Hslice, Hstr_three, Hstr_two, Hstr_one, Hv, Hp.
  exact Hw.
Qed.

(**
  [twp_hseq_no_touch] advances past a leading [no_touch] statement in a sequence under
  [twp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [keys] ([list string]) which are the protected register names.
  Takes [stmt1] and [stmt2] ([E.stmt]) which are the prefix and continuation.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [env] ([E.env]) which is the entry environment.
  Takes [heap] ([Memory.heap]) which is the entry heap.
*)
Local Lemma twp_hseq_no_touch prog specs ranks level bound invs meas keys stmt1 stmt2
    post env heap :
  no_touch prog keys stmt1 = true ->
  (forall next_env next_heap,
    (forall key, In key keys -> H.lookup key next_env = H.lookup key env) ->
    GoEffectsTotal.twp prog specs ranks level bound invs meas stmt2 post
      (fun _ _ => True) next_env next_heap) ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas (E.HSeq stmt1 stmt2) post
    (fun _ _ => True) env heap.
Proof.
  intros Hnt Hkeep.
  cbn [GoEffectsTotal.twp].
  eapply twp_no_touch; [exact Hnt | exact Hkeep].
Qed.

(**
  [twp_hseq_assoc] right-associates sequential composition under [twp].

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
Local Lemma twp_hseq_assoc prog specs ranks level bound invs meas stmt1 stmt2 stmt3
    post ret_post env heap :
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq stmt1 (E.HSeq stmt2 stmt3)) post ret_post env heap ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq (E.HSeq stmt1 stmt2) stmt3) post ret_post env heap.
Proof.
  exact id.
Qed.

(**
  [twp_hseq_own] steps an in-place [#slice.own] call at the head of a sequence under
  [twp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [slot_name] ([string]) which is the destination register.
  Takes [fn_id] ([string]) which is the intrinsic identifier.
  Takes [arg_exprs] ([list E.expr]) which are the argument expressions.
  Takes [rest] ([E.stmt]) which is the continuation statement.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [slice_val] ([Memory.mem_value]) which is the evaluated slice argument.
*)
Local Lemma twp_hseq_own prog specs ranks level bound invs meas slot_name fn_id
    arg_exprs rest post ret_post env heap slice_val :
  SliceOps.slice_call prog fn_id = Some SliceOps.Own ->
  E.eval_values prog arg_exprs env = Some [slice_val] ->
  SliceOps.hin heap slice_val 0 4294967296 ->
  H.lookup slot_name env = Some slice_val ->
  (forall owned_val next_heap,
    (forall blk off len cap,
      SliceOps.hdr_opt slice_val = Some (blk, off, len, cap) ->
      SliceOps.len (SliceOps.hdr_raw owned_val) = len) ->
    (SliceOps.hdr_opt slice_val = None ->
      slice_val = Memory.InterfaceValue None ->
      SliceOps.len (SliceOps.hdr_raw owned_val) = 0%nat) ->
    GoEffectsTotal.twp prog specs ranks level bound invs meas rest post ret_post
      (H.update slot_name owned_val env) next_heap) ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq (E.HCall [slot_name] fn_id arg_exprs) rest) post ret_post env heap.
Proof.
  intros Ho Hv Hin Hlu Hcont.
  cbn [GoEffectsTotal.twp].
  rewrite Ho, Hv.
  unfold GoEffectsExt.swp5.
  intro gen.
  destruct (own_step gen slice_val heap Hin)
    as (owned_val & next_heap & -> & _ & Hlen & Hnil & _ & _).
  unfold GoEffectsExt.w_results, GoEffectsTotal.top_level.
  cbn [Nat.leb StringOps4.assign_results].
  unfold StringOps4.assign_local.
  rewrite Hlu.
  destruct (StringOps4.H.same_shape _ _ || StringOps4.reassignable _ _).
  - exact (Hcont owned_val next_heap Hlen Hnil).
  - exact I.
Qed.

(**
  [twp_hseq_len] steps a [#slice.len] call at the head of a sequence under [twp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [slot_name] ([string]) which is the destination register.
  Takes [fn_id] ([string]) which is the intrinsic identifier.
  Takes [arg_exprs] ([list E.expr]) which are the argument expressions.
  Takes [rest] ([E.stmt]) which is the continuation statement.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [slice_val] ([Memory.mem_value]) which is the evaluated slice argument.
*)
Local Lemma twp_hseq_len prog specs ranks level bound invs meas slot_name fn_id
    arg_exprs rest post ret_post env heap slice_val :
  SliceOps.slice_call prog fn_id = Some SliceOps.Len ->
  E.eval_values prog arg_exprs env = Some [slice_val] ->
  (forall next_env,
    StringOps4.assign_local slot_name
      (SliceOps.vint (Z.of_nat (SliceOps.len (SliceOps.hdr_raw slice_val)))) env =
      Some next_env ->
    GoEffectsTotal.twp prog specs ranks level bound invs meas rest post ret_post
      next_env heap) ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq (E.HCall [slot_name] fn_id arg_exprs) rest) post ret_post env heap.
Proof.
  intros Ho Hv Hcont.
  cbn [GoEffectsTotal.twp].
  rewrite Ho, Hv.
  unfold GoEffectsExt.swp5.
  intro.
  cbn [SliceOps.eval].
  unfold GoEffectsExt.w_results, GoEffectsTotal.top_level.
  cbn [Nat.leb StringOps4.assign_results].
  destruct (StringOps4.assign_local slot_name _ env) as [next_env |] eqn:Hasgn.
  - exact (Hcont next_env eq_refl).
  - exact I.
Qed.

(**
  [twp_hseq_asg] steps a primitive assignment at the head of a sequence under [twp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [slot_name] ([string]) which is the destination register.
  Takes [rhs] ([E.expr]) which is the assigned expression.
  Takes [rest] ([E.stmt]) which is the continuation statement.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [val] ([Memory.mem_value]) which is the evaluated right-hand side.
*)
Local Lemma twp_hseq_asg prog specs ranks level bound invs meas slot_name rhs rest
    post ret_post env heap val :
  StringOps4.H.eval_expr (E.lower_expr prog env rhs) env = Some val ->
  (forall next_env,
    StringOps4.assign_local slot_name val env = Some next_env ->
    GoEffectsTotal.twp prog specs ranks level bound invs meas rest post ret_post
      next_env heap) ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq (E.HAssign slot_name rhs) rest) post ret_post env heap.
Proof.
  intros Heval Hcont.
  cbn [GoEffectsTotal.twp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec, GoEffectsTotal.top_level,
    StringOps4.heap_execute, StringOps4.write_register.
  cbn [Nat.leb].
  rewrite Heval.
  destruct (StringOps4.assign_local slot_name val env) as [next_env |] eqn:Hasgn.
  - exact (Hcont next_env eq_refl).
  - exact I.
Qed.

(**
  [twp_hif] splits a conditional statement under [twp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [cond] ([E.expr]) which is the branch condition.
  Takes [then_stmt] and [else_stmt] ([E.stmt]) which are the branch bodies.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [flag] ([bool]) which is the evaluated boolean condition.
*)
Local Lemma twp_hif prog specs ranks level bound invs meas cond then_stmt else_stmt
    post ret_post env heap flag :
  E.eval_expr prog cond env = Some (Memory.Leaf (Core.VBool flag)) ->
  (flag = true ->
    GoEffectsTotal.twp prog specs ranks level bound invs meas
      then_stmt post ret_post env heap) ->
  (flag = false ->
    GoEffectsTotal.twp prog specs ranks level bound invs meas
      else_stmt post ret_post env heap) ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HIf cond then_stmt else_stmt) post ret_post env heap.
Proof.
  intros Hc Ht Hf.
  cbn [GoEffectsTotal.twp].
  rewrite Hc.
  destruct flag; [exact (Ht eq_refl) | exact (Hf eq_refl)].
Qed.

(**
  [twp_hbreak] reduces an [E.HBreak] statement to the break continuation under [twp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the current environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Local Lemma twp_hbreak prog specs ranks level bound invs meas post ret_post env heap :
  GoEffects.on_break post env heap ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas E.HBreak post ret_post env heap.
Proof.
  exact id.
Qed.

(**
  [twp_hseq_for] unfolds a [for] loop at the head of a sequence under [twp] with
  invariant [inv_pred] and decreasing measure [meas_fn].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [cond] ([E.expr]) which is the loop guard.
  Takes [loop_body] and [post_stmt] ([E.stmt]) which are the loop body and step.
  Takes [rest] ([E.stmt]) which is the continuation after the loop.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the entry environment.
  Takes [heap] ([Memory.heap]) which is the entry heap.
  Takes [inv_pred] ([E.env -> Memory.heap -> Prop]) which is the loop invariant.
  Takes [meas_fn] ([E.env -> Memory.heap -> Z]) which is the loop measure.
*)
Local Lemma twp_hseq_for prog specs ranks level bound invs meas cond loop_body
    post_stmt rest post ret_post env heap inv_pred meas_fn :
  GoEffects.inv_lookup invs (E.HFor cond loop_body post_stmt) = inv_pred ->
  GoEffectsTotal.meas_lookup meas (E.HFor cond loop_body post_stmt) = meas_fn ->
  inv_pred env heap ->
  (forall loop_env loop_heap,
    inv_pred loop_env loop_heap ->
    GoEffects.agree (GoEffects.assigned (E.HFor cond loop_body post_stmt)) env loop_env ->
    match E.eval_expr prog cond loop_env with
    | Some (Memory.Leaf (Core.VBool true)) =>
        0 <= meas_fn loop_env loop_heap /\
        GoEffectsTotal.twp prog specs ranks level bound invs meas loop_body
          (GoEffects.Posts
            (GoEffectsTotal.twp prog specs ranks level bound invs meas post_stmt
              (GoEffects.Posts
                (fun next_env next_heap =>
                  inv_pred next_env next_heap /\
                  meas_fn next_env next_heap < meas_fn loop_env loop_heap)
                (GoEffectsTotal.twp prog specs ranks level bound invs meas
                  rest post ret_post)
                (fun _ _ => False))
              ret_post)
            (GoEffectsTotal.twp prog specs ranks level bound invs meas
              rest post ret_post)
            (GoEffectsTotal.twp prog specs ranks level bound invs meas post_stmt
              (GoEffects.Posts
                (fun next_env next_heap =>
                  inv_pred next_env next_heap /\
                  meas_fn next_env next_heap < meas_fn loop_env loop_heap)
                (GoEffectsTotal.twp prog specs ranks level bound invs meas
                  rest post ret_post)
                (fun _ _ => False))
              ret_post))
          ret_post loop_env loop_heap
    | Some (Memory.Leaf (Core.VBool false)) =>
        GoEffectsTotal.twp prog specs ranks level bound invs meas
          rest post ret_post loop_env loop_heap
    | _ => True
    end) ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq (E.HFor cond loop_body post_stmt) rest) post ret_post env heap.
Proof.
  intros Hinv Hmeas Hinit Hstep.
  cbn [GoEffectsTotal.twp].
  rewrite Hinv, Hmeas.
  exact (conj Hinit Hstep).
Qed.

(**
  [twp_hseq_call] steps a non-intrinsic function call at the head of a sequence under
  [twp].

  Takes [prog] ([E.program]) which is the lowered program.
  Takes [specs] ([string -> Sem.spec]) which supplies callee contracts.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [bound] ([Z]) which is the current rank bound.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [dests] ([list string]) which are the destination registers.
  Takes [fn_id] ([string]) which is the callee identifier.
  Takes [arg_exprs] ([list E.expr]) which are the argument expressions.
  Takes [rest] ([E.stmt]) which is the continuation statement.
  Takes [post] ([GoEffects.posts]) which is the postcondition bundle.
  Takes [ret_post] ([Sem.result -> Memory.heap -> Prop]) which is the return
  postcondition.
  Takes [env] ([E.env]) which is the caller environment.
  Takes [heap] ([Memory.heap]) which is the caller heap.
*)
Local Lemma twp_hseq_call prog specs ranks level bound invs meas dests fn_id
    arg_exprs rest post ret_post env heap :
  SliceOps.slice_call prog fn_id = None ->
  StringOps3.string_call prog fn_id = None ->
  StringOps2.string_call prog fn_id = None ->
  StringOps.string_call prog fn_id = None ->
  (forall vals callee_fn callee_env,
    E.eval_values prog arg_exprs env = Some vals ->
    E.prepare_function prog fn_id [] vals = inl (callee_fn, callee_env) ->
    GoEffects.spec_pre (specs fn_id) callee_env heap /\
    GoEffectsTotal.rank_lt
      (GoEffectsTotal.rank_level (ranks fn_id))
      (GoEffectsTotal.rank_measure (ranks fn_id) callee_env heap)
      level bound /\
    forall rets next_heap,
      GoEffects.spec_post (specs fn_id) callee_env heap rets next_heap ->
      match GoEffectsExt.w_results GoEffectsTotal.top_level dests rets env with
      | Some next_env =>
          GoEffectsTotal.twp prog specs ranks level bound invs meas
            rest post ret_post next_env next_heap
      | None => True
      end) ->
  GoEffectsTotal.twp prog specs ranks level bound invs meas
    (E.HSeq (E.HCall dests fn_id arg_exprs) rest) post ret_post env heap.
Proof.
  intros Hslice Hstr_three Hstr_two Hstr_one Hcont.
  cbn [GoEffectsTotal.twp].
  rewrite Hslice, Hstr_three, Hstr_two, Hstr_one.
  destruct (E.eval_values prog arg_exprs env) as [vals |] eqn:Hv.
  - destruct (E.prepare_function prog fn_id [] vals) as [[callee_fn callee_env] |] eqn:Hp.
    + exact (Hcont vals callee_fn callee_env eq_refl Hp).
    + exact I.
  - exact I.
Qed.

(**
  [opt_type_env] is the static typing environment preserved around the main loop of
  [optimalAlignedWireSizeCore].
*)
Local Definition opt_type_env : list (string * Memory.mem_type) :=
  [ ("#t17", Memory.Scalar Core.TBool);
    ("#t16", Memory.Word Uint64);
    ("#t15", Memory.Scalar Core.TBool);
    ("#t14", Memory.Scalar Core.TBool);
    ("#t13", Memory.Word Uint64);
    ("#t12", Memory.Word Uint64);
    ("size", Memory.Word Uint64);
    ("#t11", Memory.Word Uint64);
    ("#t10", Memory.Word Uint32);
    ("#t9", Memory.Scalar Core.TInt);
    ("#t7", Memory.Scalar Core.TBool);
    ("#t6", Memory.Word Uint64);
    ("#t5", Memory.Word Uint64);
    ("#t8", Memory.Scalar Core.TBool);
    ("#t4", Memory.Scalar Core.TBool);
    ("alignment", Memory.Word Uint64);
    ("#t3", Memory.Word Uint64);
    ("#t2", Memory.Word Uint32);
    ("#t1", Memory.Scalar Core.TInt);
    ("index", Memory.Scalar Core.TInt);
    ("#t18", Memory.Scalar Core.TInt);
    ("maximumAlignment", Memory.Word Uint64);
    ("totalBytes", Memory.Word Uint64);
    ("#t0", Memory.Scalar Core.TInt);
    ("alignments", Memory.Interface);
    ("sizes", Memory.Interface) ].

(**
  [opt_invs] binds [env_ok opt_type_env] to loop 0 of [optimalAlignedWireSizeCore] for
  partial correctness verification.

  Takes [fn_name] ([string]) which is the function name queried.
  Takes [init_env] ([E.env]) which is the entry environment.
  Takes [init_heap] ([Memory.heap]) which is the entry heap.
*)
Local Definition opt_invs
    (fn_name : string)
    (init_env : E.env)
    (init_heap : Memory.heap) : GoEffects.invariants :=
  if String.eqb fn_name "optimalAlignedWireSizeCore" then
    [(Sem.loop_of body "optimalAlignedWireSizeCore" 0, env_ok opt_type_env)]
  else
    [].

(**
  [opt_ranks] assigns a higher call-graph rank to [optimalAlignedWireSizeCore] than to
  its [alignUpWire] callee.

  Takes [fn_id] ([string]) which is the function identifier queried.
*)
Local Definition opt_ranks (fn_id : string) : GoEffectsTotal.rank :=
  if String.eqb fn_id "optimalAlignedWireSizeCore" then
    GoEffectsTotal.Rank 1 (fun _ _ => 0)
  else
    GoEffectsTotal.no_rank.

(**
  [opt_measures] supplies the loop termination measure [#t18 - index] for loop 0 of
  [optimalAlignedWireSizeCore].

  Takes [fn_name] ([string]) which is the function name queried.
  Takes [init_env] ([E.env]) which is the entry environment.
*)
Local Definition opt_measures
    (fn_name : string)
    (init_env : E.env) : GoEffectsTotal.measures :=
  if String.eqb fn_name "optimalAlignedWireSizeCore" then
    [(Sem.loop_of body "optimalAlignedWireSizeCore" 0,
      fun env _ => Sem.local_int env "#t18" - Sem.local_int env "index")]
  else
    [].

(**
  [opt_term_inv] tracks the loop index and cached slice length needed to prove
  termination of loop 0 in [optimalAlignedWireSizeCore].

  Takes [env] ([E.env]) which is the loop environment.
  Takes [heap] ([Memory.heap]) which is the loop heap.
*)
Local Definition opt_term_inv (env : E.env) (heap : Memory.heap) : Prop :=
  exists idx len_val,
    H.lookup "index" env = Some (Memory.Leaf (Core.VInt idx)) /\
    H.lookup "#t18" env = Some (Memory.Leaf (Core.VInt len_val)) /\
    0 <= idx <= len_val /\
    len_val < Core.int64_half.

(**
  [opt_term_invs] binds [opt_term_inv] to loop 0 of [optimalAlignedWireSizeCore] for
  total correctness verification.

  Takes [fn_name] ([string]) which is the function name queried.
  Takes [init_env] ([E.env]) which is the entry environment.
*)
Local Definition opt_term_invs
    (fn_name : string)
    (init_env : E.env) : GoEffects.invariants :=
  if String.eqb fn_name "optimalAlignedWireSizeCore" then
    [(Sem.loop_of body "optimalAlignedWireSizeCore" 0, opt_term_inv)]
  else
    [].

(**
  [open_prep] reduces [E.prepare_function] in hypothesis [Hprep] and extracts the
  argument type-matching hypothesis [Hvm].

  Takes [Hprep] which is the [E.prepare_function] hypothesis.
  Takes [Hvm] which names the resulting [H.values_match] hypothesis.
*)
Local Ltac open_prep Hprep Hvm :=
  unfold E.prepare_function in Hprep;
  cbn [body Sem.mk_func GoEffects.program exported_program E.functions H.lookup
       String.eqb Ascii.eqb Bool.eqb] in Hprep;
  match type of Hprep with
  | context [E.function_metadata_valid ?prog ?fn] =>
      replace (E.function_metadata_valid prog fn) with true in Hprep
        by (vm_compute; reflexivity)
  end;
  cbn -[H.values_match] in Hprep;
  match type of Hprep with
  | context [H.values_match (?v :: ?vs) ?ts] =>
      destruct (H.values_match (v :: vs) ts) eqn:Hvm; [| discriminate]
  end;
  cbn [H.values_match] in Hprep;
  inversion Hprep; subst; clear Hprep.

(**
  [opt_both] proves the empty-input postcondition ([goal_0]) and stuck freedom
  ([nostuck_goal]) for [optimalAlignedWireSizeCore] and its helper [alignUpWire].
*)
Local Lemma opt_both : goal_0 /\ nostuck_goal.
Proof.
  apply (EntryHeap.contract_nostuck body _ _ align_up_wire_specs opt_invs).
  - vm_compute.
    reflexivity.
  - cbn [GoEffectsExt.program_vc_h GoEffects.program exported_program E.functions].
    split; [| split; [| exact I]].
    + unfold GoEffectsExt.fn_vc_h, EntryHeap.with_entry, opt_invs.
      cbn [E.parameters E.function_results E.body E.result_slots
           String.eqb Ascii.eqb Bool.eqb].
      split; [reflexivity |].
      intros args arg_vals init_env Hargs Hprep heap Hpre.
      cbn [GoEffects.arg_values] in Hargs.
      destruct (H.lookup "sizes" args) as [vs |] eqn:Hvs; cbn in Hargs; [| discriminate].
      destruct (H.lookup "alignments" args) as [va |] eqn:Hva; cbn in Hargs; [| discriminate].
      injection Hargs as <-.
      open_prep Hprep Hvm.
      unfold H.values_match in Hvm.
      cbn [andb] in Hvm.
      apply andb_prop in Hvm as [Htvs Hvm].
      apply andb_prop in Hvm as [Htva _].
      destruct Hpre as [_ [_ [Hreg_s [_ [Hins [Hreg_a [_ Hina]]]]]]].
      rh_entry_slice.
      repeat apply GoEffectsExt.wp_hseq_assoc_ext.
      eapply wp_hseq_own;
        [ reflexivity
        | reflexivity
        | exact Hins
        | exact Htvs
        | reflexivity
        | intros vs' h1 Htvs' Hlen_s Hnil_s Hins1 Hpres1 ].
      cbn [H.update String.eqb Ascii.eqb Bool.eqb].
      assert (Hina1 : SliceOps.hin h1 va 0 4294967296).
      {
        unfold SliceOps.hin in *.
        destruct (SliceOps.hdr_opt va) as [[[[b o] l] c] |].
        - apply Hpres1.
          exact Hina.
        - exact Hina.
      }
      repeat apply GoEffectsExt.wp_hseq_assoc_ext.
      eapply wp_hseq_own;
        [ reflexivity
        | reflexivity
        | exact Hina1
        | exact Htva
        | reflexivity
        | intros va' h2 Htva' Hlen_a Hnil_a Hina2 Hpres2 ].
      cbn [H.update String.eqb Ascii.eqb Bool.eqb].
      assert (Hins2 :
        SliceOps.elems_in 0 4294967296
          (SliceOps.contents h2 (SliceOps.blk (SliceOps.hdr_raw vs'))))
        by (apply Hpres2; exact Hins1).
      assert (Hlt_s : Z.of_nat (SliceOps.len (SliceOps.hdr_raw vs')) < Core.int64_half).
      {
        destruct Hslice_reg0
          as [(b & o & l & c & Hhdr & _ & _ & Hle & Hlt) | [Hhdr Hnil]].
        - rewrite (Hlen_s b o l c Hhdr).
          lia.
        - rewrite (Hnil_s Hhdr Hnil).
          unfold Core.int64_half.
          lia.
      }
      assert (Hlt_a : Z.of_nat (SliceOps.len (SliceOps.hdr_raw va')) < Core.int64_half).
      {
        destruct Hslice_reg
          as [(b & o & l & c & Hhdr & _ & _ & Hle & Hlt) | [Hhdr Hnil]].
        - rewrite (Hlen_a b o l c Hhdr).
          lia.
        - rewrite (Hnil_a Hhdr Hnil).
          unfold Core.int64_half.
          lia.
      }
      repeat apply GoEffectsExt.wp_hseq_assoc_ext.
      eapply wp_hseq_len; [reflexivity | reflexivity | reflexivity |].
      cbn [H.update String.eqb Ascii.eqb Bool.eqb].
      repeat apply GoEffectsExt.wp_hseq_assoc_ext.
      eapply wp_hseq_if; [reflexivity | intro Hz | intro Hz].
      * repeat apply GoEffectsExt.wp_hseq_assoc_ext.
        eapply wp_hseq_ret; [reflexivity |].
        split.
        -- vm_compute.
           reflexivity.
        -- intros _.
           split; reflexivity.
      * repeat apply GoEffectsExt.wp_hseq_assoc_ext.
        apply wp_hseq_skip.
        assert (Hnz : RSE.length (Sem.hseq heap args "sizes") <> 0).
        {
          unfold Sem.hseq.
          rewrite Hvs.
          destruct Hslice_reg0
            as [(b & o & l & c & Hhdr & _ & _ & _ & _) | [Hhdr Hnil]].
          - rewrite (rh_hseq_length_hdr heap vs b o l c Hhdr), (Hlen_s b o l c Hhdr) in *.
            rh_bool_to_prop.
            lia.
          - rewrite (Hnil_s Hhdr Hnil) in Hz.
            discriminate.
        }
        match goal with
        | |- GoEffectsExt.wp _ _ _ _ _ _ _ _ ?R _ _ =>
            assert (HR :
              forall vs0 h0,
                H.values_match vs0 [Memory.Word Uint32; Memory.Scalar Core.TBool] = true ->
                R vs0 h0)
              by (intros vs0 h0 Hvm0;
                  split;
                  [ exact Hvm0
                  | intro Hempty; exfalso; exact (Hnz Hempty) ])
        end.
        assert (Hok0 :
          env_ok
            [ ("#t0", Memory.Scalar Core.TInt);
              ("alignments", Memory.Interface);
              ("sizes", Memory.Interface) ]
            [ ("sizes", vs');
              ("alignments", va');
              ("#t0", SliceOps.vint (Z.of_nat (SliceOps.len (SliceOps.hdr_raw vs')))) ]
            h2).
        {
          unfold env_ok.
          split; [| split].
          - intros slot_name slot_ty.
            cbn [H.lookup].
            destruct (String.eqb_spec slot_name "#t0") as [-> | ?].
            + intros [= <-].
              split; [reflexivity |].
              eexists.
              split; [reflexivity |].
              apply GoEffectsExt.scalar_valid_int64_ext; unfold Core.int64_half in *; lia.
            + destruct (String.eqb_spec slot_name "alignments") as [-> | ?].
              * intros [= <-].
                split; [reflexivity | exists va'; auto].
              * destruct (String.eqb_spec slot_name "sizes") as [-> | ?].
                -- intros [= <-].
                   split; [reflexivity | exists vs'; auto].
                -- discriminate.
          - intros slot_name val.
            cbn [H.lookup].
            destruct (String.eqb_spec slot_name "sizes") as [-> | ?].
            + intros _.
              eexists.
              reflexivity.
            + destruct (String.eqb_spec slot_name "alignments") as [-> | ?].
              * intros _.
                eexists.
                reflexivity.
              * destruct (String.eqb_spec slot_name "#t0") as [-> | ?].
                -- intros _.
                   eexists.
                   reflexivity.
                -- discriminate.
          - intros slot_name val.
            cbn [H.lookup].
            destruct (String.eqb_spec slot_name "#t0") as [-> | ?]; [discriminate |].
            destruct (String.eqb_spec slot_name "alignments") as [-> | ?].
            + intros _ [= <-].
              auto.
            + destruct (String.eqb_spec slot_name "sizes") as [-> | ?].
              * intros _ [= <-].
                auto.
              * discriminate.
        }
        repeat lazymatch goal with
        | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
            apply GoEffectsExt.wp_hseq_assoc_ext
        | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HFor _ _ _) _) _ _ _ _ =>
            fail
        | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq _ _) _ _ _ _ =>
            match type of Hok0 with
            | env_ok ?Gc _ _ =>
                eapply wp_hseq_check
                  with (ret_tys := [Memory.Word Uint32; Memory.Scalar Core.TBool])
                       (ty_env := Gc);
                [ vm_compute; reflexivity
                | exact Hok0
                | intros vs0 Hv0; exact (HR vs0 _ Hv0)
                | let next_env := fresh in
                  let Hnext := fresh in
                  intros next_env Hnext; clear Hok0; rename Hnext into Hok0 ]
            end
        end.
        repeat apply GoEffectsExt.wp_hseq_assoc_ext.
        eapply wp_hseq_for with (inv_pred := env_ok opt_type_env).
        -- cbn [GoEffects.inv_lookup].
           match goal with
           | |- (if ?cond then _ else _) = _ =>
               replace cond with true by (vm_compute; reflexivity);
               reflexivity
           end.
        -- eapply env_eqb_ok; [| | exact Hok0]; vm_compute; reflexivity.
        -- intros loop_env loop_heap Hok1 _.
           cbn [E.eval_expr].
           repeat apply GoEffectsExt.wp_hseq_assoc_ext.
           destruct (proj1 Hok1 "index" (Memory.Scalar Core.TInt) eq_refl)
             as [_ [vi [Hvi Hti]]],
             (proj1 Hok1 "#t18" (Memory.Scalar Core.TInt) eq_refl)
             as [_ [vn [Hvn Htn]]].
           destruct (EntryHeap.typed_int_inv _ Hti) as [idx [-> _]],
                    (EntryHeap.typed_int_inv _ Htn) as [n [-> _]].
           eapply wp_hif.
           ++ cbn [E.eval_expr].
              rewrite Hvi, Hvn.
              reflexivity.
           ++ intros _.
              eapply wp_check_stmt
                with (ret_tys := [Memory.Word Uint32; Memory.Scalar Core.TBool])
                     (ty_env := opt_type_env)
                     (opt_env := Some opt_type_env).
              ** vm_compute.
                 reflexivity.
              ** exact Hok1.
              ** intros vs0 Hv0.
                 exact (HR vs0 _ Hv0).
              ** intros mid_env Hok2.
                 cbn [GoEffects.on_normal].
                 eapply wp_check_stmt
                   with (ret_tys := [Memory.Word Uint32; Memory.Scalar Core.TBool])
                        (ty_env := opt_type_env)
                        (opt_env := Some opt_type_env).
                 --- vm_compute.
                     reflexivity.
                 --- exact Hok2.
                 --- intros vs0 Hv0.
                     exact (HR vs0 _ Hv0).
                 --- intros next_env Hok3.
                     exact Hok3.
           ++ intros _.
              apply wp_hbreak.
              cbn [GoEffects.on_break].
              repeat apply GoEffectsExt.wp_hseq_assoc_ext.
              destruct Hok1 as (Ha1 & Ha2 & Ha3).
              destruct (Ha1 "totalBytes" (Memory.Word Uint64) eq_refl)
                as [_ [vtb [Htb Httb]]],
                (Ha1 "maximumAlignment" (Memory.Word Uint64) eq_refl)
                as [_ [vma [Hma Htma]]].
              eapply wp_hseq_call.
              ** reflexivity.
              ** reflexivity.
              ** reflexivity.
              ** reflexivity.
              ** cbn [E.eval_values E.eval_expr].
                 rewrite Htb, Hma.
                 reflexivity.
              ** unfold E.prepare_function.
                 cbn [body Sem.mk_func GoEffects.program exported_program E.functions
                      H.lookup String.eqb Ascii.eqb Bool.eqb].
                 match goal with
                 | |- context [E.function_metadata_valid ?prog ?fn] =>
                     replace (E.function_metadata_valid prog fn) with true
                       by (vm_compute; reflexivity)
                 end.
                 cbn -[H.values_match].
                 unfold H.values_match.
                 rewrite Httb, Htma.
                 reflexivity.
              ** unfold GoEffects.arity, GoEffects.ret_hyp, GoEffects.spec_pre,
                   GoEffects.spec_post, align_up_wire_specs.
                 cbn [andb List.length Nat.eqb String.eqb Ascii.eqb Bool.eqb].
                 split; [exact I |].
                 intros rets h4 -> Hret.
                 unfold H.values_match in Hret.
                 destruct rets as [| val [| ? ?]]; cbn in Hret.
                 --- discriminate.
                 --- rewrite andb_true_r in Hret.
                     unfold GoEffectsExt.w_results.
                     cbn [Nat.leb StringOps4.assign_results].
                     match goal with
                     | |- context [StringOps4.assign_local ?nm val loop_env] =>
                         destruct (assign_env_ok opt_type_env
                           ((nm, Memory.Word Uint64) :: opt_type_env) loop_env loop_heap
                           nm (Memory.Word Uint64) val eq_refl eq_refl Hret
                           (conj Ha1 (conj Ha2 Ha3))) as [_ [Hasgn Hok4]];
                         rewrite Hasgn;
                         cbn [StringOps4.assign_results];
                         eapply wp_check_stmt
                           with (ret_tys := [Memory.Word Uint32; Memory.Scalar Core.TBool])
                                (ty_env := (nm, Memory.Word Uint64) :: opt_type_env)
                                (opt_env := None);
                         [ vm_compute; reflexivity
                         | exact Hok4
                         | intros vs0 Hv0; exact (HR vs0 _ Hv0)
                         | exact I ]
                     end.
                 --- rewrite andb_false_r in Hret.
                     discriminate.
    + unfold GoEffectsExt.fn_vc_h, EntryHeap.with_entry, align_up_wire_specs.
      cbn [E.parameters E.function_results E.body E.result_slots
           String.eqb Ascii.eqb Bool.eqb].
      split; [reflexivity |].
      intros args arg_vals init_env Hargs Hprep heap _.
      cbn [GoEffects.arg_values] in Hargs.
      destruct (H.lookup "value" args) as [vv |] eqn:Hvv; cbn in Hargs; [| discriminate].
      destruct (H.lookup "alignment" args) as [va |] eqn:Hva; cbn in Hargs; [| discriminate].
      injection Hargs as <-.
      open_prep Hprep Hvm.
      unfold H.values_match in Hvm.
      cbn [andb] in Hvm.
      apply andb_prop in Hvm as [Hvv' Hvm].
      apply andb_prop in Hvm as [Hva' _].
      assert (Hok :
        env_ok
          [("alignment", Memory.Word Uint64); ("value", Memory.Word Uint64)]
          [("value", vv); ("alignment", va)]
          heap).
      {
        unfold env_ok.
        split; [| split].
        - intros slot_name slot_ty.
          cbn [H.lookup].
          destruct (String.eqb_spec slot_name "alignment") as [-> | ?].
          + intros [= <-].
            split; [reflexivity | exists va; auto].
          + destruct (String.eqb_spec slot_name "value") as [-> | ?].
            * intros [= <-].
              split; [reflexivity | exists vv; auto].
            * discriminate.
        - intros slot_name val.
          cbn [H.lookup].
          destruct (String.eqb_spec slot_name "value") as [-> | ?].
          + intros _.
            eexists.
            reflexivity.
          + destruct (String.eqb_spec slot_name "alignment") as [-> | ?].
            * intros _.
              eexists.
              reflexivity.
            * discriminate.
        - intros slot_name val.
          cbn [H.lookup].
          destruct (String.eqb_spec slot_name "alignment"); [discriminate |].
          destruct (String.eqb_spec slot_name "value"); discriminate.
      }
      eapply wp_check_stmt
        with (ret_tys := [Memory.Word Uint64])
             (ty_env := [("alignment", Memory.Word Uint64); ("value", Memory.Word Uint64)])
             (opt_env := None).
      * vm_compute.
        reflexivity.
      * exact Hok.
      * intros vs0 Hvm0.
        split; [exact Hvm0 | reflexivity].
      * exact I.
Qed.

(**
  [optimalAlignedWireSizeCore_contract] proves the contract postcondition and
  termination of [optimalAlignedWireSizeCore].
*)
Theorem optimalAlignedWireSizeCore_contract : subject_goal.
Proof.
  unfold subject_goal.
  split; [exact (proj1 opt_both) |].
  unfold goal_1.
  apply (GoEffectsTotal.terminates_from_heap_of_tvc body _ (fun _ => Sem.no_spec)
    opt_term_invs opt_measures opt_ranks).
  cbn [GoEffectsTotal.tprogram_vc GoEffects.program exported_program E.functions].
  split; [| split; [| exact I]].
  - unfold GoEffectsTotal.tfn_vc, EntryHeap.with_entry, opt_term_invs,
      opt_measures, opt_ranks.
    cbn [E.parameters E.function_results E.body E.result_slots
         String.eqb Ascii.eqb Bool.eqb
         GoEffectsTotal.rank_level GoEffectsTotal.rank_measure].
    split; [reflexivity |].
    intros args arg_vals init_env Hargs Hprep heap Hpre.
    cbn [GoEffects.arg_values] in Hargs.
    destruct (H.lookup "sizes" args) as [vs |] eqn:Hvs; cbn in Hargs; [| discriminate].
    destruct (H.lookup "alignments" args) as [va |] eqn:Hva; cbn in Hargs; [| discriminate].
    injection Hargs as <-.
    open_prep Hprep Hvm.
    destruct Hpre as [_ [_ [Hregs [_ [Hins _]]]]].
    rh_entry_slice.
    repeat apply twp_hseq_assoc.
    eapply twp_hseq_own;
      [ reflexivity
      | reflexivity
      | exact Hins
      | reflexivity
      | intros vs' h1 Hlen_s Hnil_s ].
    cbn [H.update String.eqb Ascii.eqb Bool.eqb].
    assert (Hsz : H.lookup "sizes" [("sizes", vs'); ("alignments", va)] = Some vs')
      by reflexivity.
    repeat lazymatch goal with
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
        apply twp_hseq_assoc
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HCall ["#t18"] _ _) _) _ _ _ _ =>
        fail
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq _ _) _ _ _ _ =>
        eapply twp_hseq_no_touch with (keys := ["sizes"]);
        [ vm_compute; reflexivity
        | let next_env := fresh in
          let next_heap := fresh in
          let Hkp := fresh in
          intros next_env next_heap Hkp;
          assert (Hsz' : H.lookup "sizes" next_env = Some vs') by
            (rewrite (Hkp "sizes" (or_introl eq_refl)); exact Hsz);
          clear Hsz Hkp;
          rename Hsz' into Hsz ]
    end.
    repeat apply twp_hseq_assoc.
    eapply twp_hseq_len;
      [ reflexivity
      | cbn [E.eval_values E.eval_expr]; rewrite Hsz; reflexivity
      | intros rho_n Han ].
    repeat apply twp_hseq_assoc.
    eapply twp_hseq_asg; [reflexivity | intros rho_i Hai].
    assert (Hi0 : H.lookup "index" rho_i = Some (Memory.Leaf (Core.VInt 0))) by
      (rewrite (assign4_lookup _ _ _ _ _ Hai); reflexivity).
    assert (Hn0 :
      H.lookup "#t18" rho_i =
        Some (Memory.Leaf (Core.VInt (Z.of_nat (SliceOps.len (SliceOps.hdr_raw vs')))))) by
      (rewrite (assign4_lookup _ _ _ _ _ Hai);
       cbn [String.eqb Ascii.eqb Bool.eqb];
       rewrite (assign4_lookup _ _ _ _ _ Han);
       reflexivity).
    repeat lazymatch goal with
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
        apply twp_hseq_assoc
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HFor _ _ _) _) _ _ _ _ =>
        fail
    | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq _ _) _ _ _ _ =>
        eapply twp_hseq_no_touch with (keys := ["index"; "#t18"]);
        [ vm_compute; reflexivity
        | let next_env := fresh in
          let next_heap := fresh in
          let Hkp := fresh in
          intros next_env next_heap Hkp;
          assert (Hi' : H.lookup "index" next_env = Some (Memory.Leaf (Core.VInt 0))) by
            (rewrite (Hkp "index" (or_introl eq_refl)); exact Hi0);
          assert (Hn' :
            H.lookup "#t18" next_env =
              Some (Memory.Leaf
                (Core.VInt (Z.of_nat (SliceOps.len (SliceOps.hdr_raw vs')))))) by
            (rewrite (Hkp "#t18" (or_intror (or_introl eq_refl))); exact Hn0);
          clear Hi0 Hn0 Hkp;
          rename Hi' into Hi0;
          rename Hn' into Hn0 ]
    end.
    repeat apply twp_hseq_assoc.
    eapply twp_hseq_for
      with (inv_pred := opt_term_inv)
           (meas_fn := fun env _ => Sem.local_int env "#t18" - Sem.local_int env "index").
    + cbn [GoEffects.inv_lookup].
      match goal with
      | |- (if ?cond then _ else _) = _ =>
          replace cond with true by (vm_compute; reflexivity);
          reflexivity
      end.
    + cbn [GoEffectsTotal.meas_lookup].
      match goal with
      | |- (if ?cond then _ else _) = _ =>
          replace cond with true by (vm_compute; reflexivity);
          reflexivity
      end.
    + assert (Hlt_s : Z.of_nat (SliceOps.len (SliceOps.hdr_raw vs')) < Core.int64_half).
      {
        destruct Hslice_reg
          as [(b & o & l & c & Hhdr & _ & _ & Hle & Hlt) | [Hhdr Hnil]].
        - rewrite (Hlen_s b o l c Hhdr).
          lia.
        - rewrite (Hnil_s Hhdr Hnil).
          unfold Core.int64_half.
          lia.
      }
      unfold opt_term_inv.
      exists 0, (Z.of_nat (SliceOps.len (SliceOps.hdr_raw vs'))).
      repeat split; try assumption; lia.
    + intros loop_env loop_heap (idx & len_val & Hidx & Hn & Hidx0 & Hnh) _.
      cbn [E.eval_expr].
      split.
      * unfold Sem.local_int, GoEffects.local_int, GoEffects.int.
        rewrite Hidx, Hn.
        cbn.
        lia.
      * eapply twp_hif.
        -- cbn [E.eval_expr].
           rewrite Hidx, Hn.
           reflexivity.
        -- intro Hlt.
           apply Z.ltb_lt in Hlt.
           eapply twp_no_touch with (keys := ["index"; "#t18"]);
             [ vm_compute; reflexivity
             | intros mid_env mid_heap Hkeep; cbn [GoEffects.on_normal] ].
           assert (Hidx2 : H.lookup "index" mid_env = Some (Memory.Leaf (Core.VInt idx))) by
             (rewrite (Hkeep "index" (or_introl eq_refl)); exact Hidx).
           assert (Hn2 : H.lookup "#t18" mid_env = Some (Memory.Leaf (Core.VInt len_val))) by
             (rewrite (Hkeep "#t18" (or_intror (or_introl eq_refl))); exact Hn).
           apply (twp_inc _ _ _ _ _ _ _ _ _ _ _ _ Hidx2).
           cbn [GoEffects.on_normal].
           rewrite (Core.normalize64_identity (idx + 1)) by
             (unfold Core.signed64, Core.int64_half in *; lia).
           split.
           ++ exists (idx + 1), len_val.
              repeat split;
                try (rewrite GoEffects.lookup_update;
                     cbn [String.eqb Ascii.eqb Bool.eqb];
                     first [reflexivity | exact Hn2]);
                lia.
           ++ unfold Sem.local_int, GoEffects.local_int, GoEffects.int.
              rewrite !GoEffects.lookup_update.
              cbn [String.eqb Ascii.eqb Bool.eqb].
              rewrite Hidx, Hn, Hn2.
              cbn.
              lia.
        -- intros _.
           apply twp_hbreak.
           cbn [GoEffects.on_break].
           repeat apply twp_hseq_assoc.
           apply twp_hseq_call; [reflexivity | reflexivity | reflexivity | reflexivity |].
           intros vs0 callee_fn callee_env _ _.
           split; [exact I |].
           split; [exact I |].
           intros rets next_heap _.
           destruct (GoEffectsExt.w_results _ _ _ _).
           ++ eapply twp_no_touch with (keys := []);
                [vm_compute; reflexivity | intros; exact I].
           ++ exact I.
  - unfold GoEffectsTotal.tfn_vc, EntryHeap.with_entry, opt_term_invs,
      opt_measures, opt_ranks.
    cbn [E.parameters E.function_results E.body E.result_slots
         String.eqb Ascii.eqb Bool.eqb
         GoEffectsTotal.rank_level GoEffectsTotal.rank_measure].
    split; [reflexivity |].
    intros.
    apply (twp_no_touch _ _ _ _ _ _ _ []).
    + vm_compute.
      reflexivity.
    + intros.
      exact I.
Qed.

(**
  [optimalAlignedWireSizeCore_contract_nostuck] proves that [optimalAlignedWireSizeCore]
  never gets stuck under its contract preconditions.
*)
Theorem optimalAlignedWireSizeCore_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 opt_both).
Qed.
