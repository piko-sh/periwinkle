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
From Proofs.proofs.wire Require Import SearchHelpers SearchCore.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [ski_section_type] describes the memory struct layout matching Go's section
  descriptor fields inside [wire.StringKeyIndex].
*)
Definition ski_section_type : Memory.mem_type :=
  Memory.Struct
    [("Offset", Memory.Word Words.Uint32);
     ("ByteLength", Memory.Word Words.Uint32);
     ("Count", Memory.Word Words.Uint32);
     ("Stride", Memory.Word Words.Uint32);
     ("Present", Memory.Scalar Core.TBool);
     ("Flags", Memory.Scalar Core.TInt)].

(**
  [ski_type] describes the memory struct layout matching Go's
  [wire.StringKeyIndex].
*)
Definition ski_type : Memory.mem_type :=
  Memory.Struct
    [("Buffer", Memory.Interface);
     ("StringOffsets", Memory.Interface);
     ("StringData", Memory.Interface);
     ("Section", ski_section_type);
     ("RefVector", ski_section_type);
     ("Start", Memory.Word Words.Uint32);
     ("Count", Memory.Word Words.Uint32);
     ("KeyOffset", Memory.Word Words.Uint32);
     ("StringCount", Memory.Word Words.Uint32);
     ("Offsets16", Memory.Scalar Core.TBool)].

(**
  [ski_rec] constructs a [Memory.RecordValue] matching [ski_type] from its
  flattened field values.

  Takes [buf_val] ([Memory.mem_value]) which is the [Buffer] byte slice.
  Takes [offsets_val] ([Memory.mem_value]) which is the [StringOffsets] slice.
  Takes [data_val] ([Memory.mem_value]) which is the [StringData] slice.
  Takes [sec_off] ([Z]) which is [Section.Offset].
  Takes [sec_bytes] ([Z]) which is [Section.ByteLength].
  Takes [sec_cnt] ([Z]) which is [Section.Count].
  Takes [sec_stride] ([Z]) which is [Section.Stride].
  Takes [sec_pres] ([bool]) which is [Section.Present].
  Takes [sec_flags] ([Z]) which is [Section.Flags].
  Takes [ref_off] ([Z]) which is [RefVector.Offset].
  Takes [ref_bytes] ([Z]) which is [RefVector.ByteLength].
  Takes [ref_cnt] ([Z]) which is [RefVector.Count].
  Takes [ref_stride] ([Z]) which is [RefVector.Stride].
  Takes [ref_pres] ([bool]) which is [RefVector.Present].
  Takes [ref_flags] ([Z]) which is [RefVector.Flags].
  Takes [start] ([Z]) which is [Start].
  Takes [count] ([Z]) which is [Count].
  Takes [key_off] ([Z]) which is [KeyOffset].
  Takes [str_count] ([Z]) which is [StringCount].
  Takes [offsets16] ([bool]) which is [Offsets16].
*)
Definition ski_rec buf_val offsets_val data_val
    sec_off sec_bytes sec_cnt sec_stride sec_pres sec_flags
    ref_off ref_bytes ref_cnt ref_stride ref_pres ref_flags
    start count key_off str_count offsets16 : Memory.mem_value :=
  Memory.RecordValue
    [("Buffer", buf_val);
     ("StringOffsets", offsets_val);
     ("StringData", data_val);
     ("Section", Memory.RecordValue
       [("Offset", Memory.WordValue (Words.Word Words.Uint32 sec_off));
        ("ByteLength", Memory.WordValue (Words.Word Words.Uint32 sec_bytes));
        ("Count", Memory.WordValue (Words.Word Words.Uint32 sec_cnt));
        ("Stride", Memory.WordValue (Words.Word Words.Uint32 sec_stride));
        ("Present", Memory.Leaf (Core.VBool sec_pres));
        ("Flags", Memory.Leaf (Core.VInt sec_flags))]);
     ("RefVector", Memory.RecordValue
       [("Offset", Memory.WordValue (Words.Word Words.Uint32 ref_off));
        ("ByteLength", Memory.WordValue (Words.Word Words.Uint32 ref_bytes));
        ("Count", Memory.WordValue (Words.Word Words.Uint32 ref_cnt));
        ("Stride", Memory.WordValue (Words.Word Words.Uint32 ref_stride));
        ("Present", Memory.Leaf (Core.VBool ref_pres));
        ("Flags", Memory.Leaf (Core.VInt ref_flags))]);
     ("Start", Memory.WordValue (Words.Word Words.Uint32 start));
     ("Count", Memory.WordValue (Words.Word Words.Uint32 count));
     ("KeyOffset", Memory.WordValue (Words.Word Words.Uint32 key_off));
     ("StringCount", Memory.WordValue (Words.Word Words.Uint32 str_count));
     ("Offsets16", Memory.Leaf (Core.VBool offsets16))].

(**
  [ski_rec_typed] proves that [ski_rec] satisfies [Memory.typed ski_type] when
  its slices are well-typed interfaces and its scalar fields are in range.

  Takes [buf_val] ([Memory.mem_value]) which is the [Buffer] byte slice.
  Takes [offsets_val] ([Memory.mem_value]) which is the [StringOffsets] slice.
  Takes [data_val] ([Memory.mem_value]) which is the [StringData] slice.
  Takes [sec_off] ([Z]) which is [Section.Offset].
  Takes [sec_bytes] ([Z]) which is [Section.ByteLength].
  Takes [sec_cnt] ([Z]) which is [Section.Count].
  Takes [sec_stride] ([Z]) which is [Section.Stride].
  Takes [sec_pres] ([bool]) which is [Section.Present].
  Takes [sec_flags] ([Z]) which is [Section.Flags].
  Takes [ref_off] ([Z]) which is [RefVector.Offset].
  Takes [ref_bytes] ([Z]) which is [RefVector.ByteLength].
  Takes [ref_cnt] ([Z]) which is [RefVector.Count].
  Takes [ref_stride] ([Z]) which is [RefVector.Stride].
  Takes [ref_pres] ([bool]) which is [RefVector.Present].
  Takes [ref_flags] ([Z]) which is [RefVector.Flags].
  Takes [start] ([Z]) which is [Start].
  Takes [count] ([Z]) which is [Count].
  Takes [key_off] ([Z]) which is [KeyOffset].
  Takes [str_count] ([Z]) which is [StringCount].
  Takes [offsets16] ([bool]) which is [Offsets16].
*)
Lemma ski_rec_typed buf_val offsets_val data_val
    sec_off sec_bytes sec_cnt sec_stride sec_pres sec_flags
    ref_off ref_bytes ref_cnt ref_stride ref_pres ref_flags
    start count key_off str_count offsets16 :
  Memory.typed Memory.Interface buf_val = true ->
  Memory.typed Memory.Interface offsets_val = true ->
  Memory.typed Memory.Interface data_val = true ->
  0 <= sec_off < 4294967296 ->
  0 <= sec_bytes < 4294967296 ->
  0 <= sec_cnt < 4294967296 ->
  0 <= sec_stride < 4294967296 ->
  0 <= ref_off < 4294967296 ->
  0 <= ref_bytes < 4294967296 ->
  0 <= ref_cnt < 4294967296 ->
  0 <= ref_stride < 4294967296 ->
  0 <= start < 4294967296 ->
  0 <= count < 4294967296 ->
  0 <= key_off < 4294967296 ->
  0 <= str_count < 4294967296 ->
  Memory.scalar_valid Core.TInt (Core.VInt sec_flags) = true ->
  Memory.scalar_valid Core.TInt (Core.VInt ref_flags) = true ->
  Memory.typed ski_type
    (ski_rec buf_val offsets_val data_val
       sec_off sec_bytes sec_cnt sec_stride sec_pres sec_flags
       ref_off ref_bytes ref_cnt ref_stride ref_pres ref_flags
       start count key_off str_count offsets16) = true.
Proof.
  intros Hbuf Hoffsets Hdat ? ? ? ? ? ? ? ? ? ? ? ? Hsf Hrf.
  cbn [Memory.typed] in Hbuf, Hoffsets, Hdat.
  cbn [ski_type ski_section_type ski_rec Memory.typed Words.typed
       Words.kind_eqb Words.value_kind Words.value_integer
       String.eqb Ascii.eqb Bool.eqb andb].
  rewrite Hbuf, Hoffsets, Hdat, Hsf, Hrf,
          !GoEffectsExt.value_validb_u32_of_bounds_ext by lia.
  reflexivity.
Qed.

(**
  [with_value_object] simplifies updating the value of a [Memory.Object] while
  preserving the [Memory.Object] head for downstream heap rewrites.

  Takes [obj_ty] ([Memory.mem_type]) which is the object type.
  Takes [old_val] ([Memory.mem_value]) which is the previous object value.
  Takes [new_val] ([Memory.mem_value]) which is the replacement object value.
*)
Lemma with_value_object obj_ty old_val new_val :
  Memory.with_value (Memory.Object obj_ty old_val) new_val =
  Memory.Object obj_ty new_val.
Proof.
  reflexivity.
Qed.

(**
  [type_at_snoc] evaluates [Memory.type_at] on the object most recently
  appended to [heap] using its typing witness directly.

  Takes [heap] ([Memory.heap]) which is the prefix heap.
  Takes [obj_ty] ([Memory.mem_type]) which is the appended object's type.
  Takes [obj_val] ([Memory.mem_value]) which is the appended object's value.
  Takes [path] ([Memory.path]) which is the field path within the object.
*)
Lemma type_at_snoc heap obj_ty obj_val path :
  Memory.typed obj_ty obj_val = true ->
  Memory.type_at (heap ++ [Memory.Object obj_ty obj_val])%list
    (Memory.Addr (S (List.length heap)) path) =
  Memory.type_path obj_ty path.
Proof.
  intros Htyped.
  unfold Memory.type_at.
  rewrite nth_error_snoc.
  cbn [Memory.Object Memory.object_type Memory.object_value].
  rewrite Htyped.
  reflexivity.
Qed.

(**
  [type_at_nth] evaluates [Memory.type_at] on an existing heap object
  identified by [nth_error].

  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [idx] ([nat]) which is the zero-based object slot index.
  Takes [obj_ty] ([Memory.mem_type]) which is the object's type.
  Takes [obj_val] ([Memory.mem_value]) which is the object's value.
  Takes [path] ([Memory.path]) which is the field path within the object.
*)
Lemma type_at_nth heap idx obj_ty obj_val path :
  nth_error heap idx = Some (Memory.Object obj_ty obj_val) ->
  Memory.typed obj_ty obj_val = true ->
  Memory.type_at heap (Memory.Addr (S idx) path) =
  Memory.type_path obj_ty path.
Proof.
  intros Hnth Htyped.
  unfold Memory.type_at.
  rewrite Hnth.
  cbn [Memory.Object Memory.object_type Memory.object_value].
  rewrite Htyped.
  reflexivity.
Qed.

(**
  [load_snoc] evaluates [Memory.load] on the object most recently appended to
  [heap] using its typing witness directly.

  Takes [heap] ([Memory.heap]) which is the prefix heap.
  Takes [obj_ty] ([Memory.mem_type]) which is the appended object's type.
  Takes [obj_val] ([Memory.mem_value]) which is the appended object's value.
  Takes [path] ([Memory.path]) which is the field path within the object.
*)
Lemma load_snoc heap obj_ty obj_val path :
  Memory.typed obj_ty obj_val = true ->
  Memory.load (heap ++ [Memory.Object obj_ty obj_val])%list
    (Memory.Addr (S (List.length heap)) path) =
  Memory.read_path obj_val path.
Proof.
  intros Htyped.
  unfold Memory.load.
  rewrite nth_error_snoc.
  cbn [Memory.Object Memory.object_type Memory.object_value].
  rewrite Htyped.
  reflexivity.
Qed.

(**
  [load_nth] evaluates [Memory.load] on an existing heap object identified by
  [nth_error].

  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [idx] ([nat]) which is the zero-based object slot index.
  Takes [obj_ty] ([Memory.mem_type]) which is the object's type.
  Takes [obj_val] ([Memory.mem_value]) which is the object's value.
  Takes [path] ([Memory.path]) which is the field path within the object.
*)
Lemma load_nth heap idx obj_ty obj_val path :
  nth_error heap idx = Some (Memory.Object obj_ty obj_val) ->
  Memory.typed obj_ty obj_val = true ->
  Memory.load heap (Memory.Addr (S idx) path) =
  Memory.read_path obj_val path.
Proof.
  intros Hnth Htyped.
  unfold Memory.load.
  rewrite Hnth.
  cbn [Memory.Object Memory.object_type Memory.object_value].
  rewrite Htyped.
  reflexivity.
Qed.

(**
  [store_snoc] evaluates [Memory.store] on the object most recently appended
  to [heap] in a single step without re-traversing the heap list.

  Takes [heap] ([Memory.heap]) which is the prefix heap.
  Takes [obj_ty] ([Memory.mem_type]) which is the appended object's type.
  Takes [obj_val] ([Memory.mem_value]) which is the previous object value.
  Takes [path] ([Memory.path]) which is the field path being updated.
  Takes [new_val] ([Memory.mem_value]) which is the value written at [path].
  Takes [written] ([Memory.mem_value]) which is the updated record value.
*)
Lemma store_snoc heap obj_ty obj_val path new_val written :
  Memory.typed obj_ty obj_val = true ->
  Memory.write_path obj_val path new_val = Memory.Ok written ->
  Memory.typed obj_ty written = true ->
  Memory.store (heap ++ [Memory.Object obj_ty obj_val])%list
    (Memory.Addr (S (List.length heap)) path) new_val =
  Memory.Ok (heap ++ [Memory.Object obj_ty written])%list.
Proof.
  intros Htyped_old Hwrite Htyped_new.
  unfold Memory.store.
  rewrite nth_error_snoc.
  cbn [Memory.Object Memory.object_type Memory.object_value].
  rewrite Htyped_old, Hwrite.
  cbn [Memory.bind].
  rewrite Htyped_new, put_nth_snoc, with_value_object.
  reflexivity.
Qed.

(**
  [no_bs] checks recursively that a memory type contains no [Memory.ByteString]
  fields or elements.

  Takes [mem_ty] ([Memory.mem_type]) which is the memory type to inspect.
*)
Fixpoint no_bs (mem_ty : Memory.mem_type) : bool :=
  match mem_ty with
  | Memory.ByteString      => false
  | Memory.Struct fields   => forallb (fun field => no_bs (snd field)) fields
  | Memory.Array _ elem_ty => no_bs elem_ty
  | _                      => true
  end.

(**
  [same_shape_typed_gen] proves that any two values well-typed at the same
  byte-string-free memory type share the same runtime shape.

  Takes [mem_ty] ([Memory.mem_type]) which is the shared memory type.
  Takes [first_val] ([Memory.mem_value]) which is the first typed value.
  Takes [second_val] ([Memory.mem_value]) which is the second typed value.
*)
Lemma same_shape_typed_gen :
  forall mem_ty first_val second_val,
    no_bs mem_ty = true ->
    Memory.typed mem_ty first_val = true ->
    Memory.typed mem_ty second_val = true ->
    StringOps4.H.same_shape first_val second_val = true.
Proof.
  fix IH 1.
  intros mem_ty first_val second_val Hno_bs Htyped_first Htyped_second.
  destruct mem_ty; destruct first_val; try discriminate;
    destruct second_val; try discriminate.
  - destruct leaf, v, v0; cbn in Htyped_first, Htyped_second |- *; try discriminate.
    all: reflexivity.
  - cbn in Hno_bs, Htyped_first, Htyped_second |- *.
    revert fields0 fields1 Htyped_first Htyped_second.
    induction fields as [| [fname fty] rest IHr];
      intros [| [name1 val1] rest1] [| [name2 val2] rest2] Htyped_first Htyped_second;
      try discriminate.
    + reflexivity.
    + cbn in Hno_bs, Htyped_first, Htyped_second |- *.
      apply andb_prop in Hno_bs as [Hfty Hno_bs].
      apply andb_prop in Htyped_first as [Hfield_first Hrest_first].
      apply andb_prop in Hfield_first as [Ename1 Hvalue_first].
      apply andb_prop in Htyped_second as [Hfield_second Hrest_second].
      apply andb_prop in Hfield_second as [Ename2 Hvalue_second].
      apply String.eqb_eq in Ename1.
      apply String.eqb_eq in Ename2.
      subst.
      rewrite String.eqb_refl.
      rewrite (IH fty val1 val2 Hfty Hvalue_first Hvalue_second).
      rewrite (IHr Hno_bs rest1 rest2 Hrest_first Hrest_second).
      reflexivity.
  - cbn in Hno_bs, Htyped_first, Htyped_second |- *.
    apply andb_prop in Htyped_first as [Elen1 Harray_first].
    apply andb_prop in Htyped_second as [Elen2 Harray_second].
    apply Nat.eqb_eq in Elen1.
    apply Nat.eqb_eq in Elen2.
    subst.
    revert elements0 Elen2 Harray_first Harray_second.
    induction elements as [| elem1 rest1 IHr];
      intros [| elem2 rest2] Elen2 Harray_first Harray_second;
      try discriminate.
    + reflexivity.
    + cbn in Elen2, Harray_first, Harray_second |- *.
      apply andb_prop in Harray_first as [Helement_first Hrest_first].
      apply andb_prop in Harray_second as [Helement_second Hrest_second].
      rewrite (IH mem_ty elem1 elem2 Hno_bs Helement_first Helement_second).
      rewrite (IHr rest2 ltac:(lia) Hrest_first Hrest_second).
      reflexivity.
  - cbn in Htyped_first, Htyped_second |- *.
    apply String.eqb_eq in Htyped_first.
    apply String.eqb_eq in Htyped_second.
    subst.
    apply String.eqb_refl.
  - cbn in Htyped_first, Htyped_second |- *.
    apply andb_prop in Htyped_first as [Etag1 Hvalue_first].
    apply andb_prop in Htyped_second as [Etag2 Hvalue_second].
    apply String.eqb_eq in Etag1.
    apply String.eqb_eq in Etag2.
    subst.
    rewrite String.eqb_refl, Hvalue_first, Hvalue_second.
    reflexivity.
  - cbn in Htyped_first, Htyped_second |- *.
    rewrite Htyped_first, Htyped_second.
    reflexivity.
  - reflexivity.
  - exact (same_shape_word _ _ _ Htyped_first Htyped_second).
Qed.

(**
  [same_shape_typed_ski] specialises [same_shape_typed_gen] to [ski_type].

  Takes [first_val] ([Memory.mem_value]) which is the first index record.
  Takes [second_val] ([Memory.mem_value]) which is the second index record.
*)
Lemma same_shape_typed_ski first_val second_val :
  Memory.typed ski_type first_val = true ->
  Memory.typed ski_type second_val = true ->
  StringOps4.H.same_shape first_val second_val = true.
Proof.
  exact (same_shape_typed_gen ski_type first_val second_val eq_refl).
Qed.

(**
  [word_u32_bounds] extracts the unsigned 32-bit range from [Words.typed].

  Takes [word_val] ([Words.word]) which is the typed unsigned 32-bit word.
*)
Lemma word_u32_bounds word_val :
  Words.typed Words.Uint32 word_val = true ->
  0 <= Words.value_integer word_val < 4294967296.
Proof.
  intros Htyped.
  destruct word_val as [kind int_val].
  unfold Words.typed in Htyped.
  apply andb_prop in Htyped as [Hkind Hvalid].
  apply Words.kind_eqb_true_iff in Hkind.
  cbn in Hkind.
  subst kind.
  apply (proj1 (Words.uint32_range _)).
  apply (proj1 (Words.validb_true_iff _ _)).
  exact Hvalid.
Qed.

(**
  [scalar_int_bounds] extracts [Memory.scalar_valid] for an integer leaf from
  its [Memory.typed] judgement.

  Takes [int_val] ([Z]) which is the integer scalar value.
*)
Lemma scalar_int_bounds int_val :
  Memory.typed (Memory.Scalar Core.TInt) (Memory.Leaf (Core.VInt int_val)) = true ->
  Memory.scalar_valid Core.TInt (Core.VInt int_val) = true.
Proof.
  intros Htyped.
  exact Htyped.
Qed.

(**
  [scalar_valid_int_range] extracts the signed 64-bit bounds from
  [Memory.scalar_valid] for an integer leaf.

  Takes [int_val] ([Z]) which is the validated integer scalar value.
*)
Lemma scalar_valid_int_range int_val :
  Memory.scalar_valid Core.TInt (Core.VInt int_val) = true ->
  -9223372036854775808 <= int_val < 9223372036854775808.
Proof.
  cbn [Memory.scalar_valid].
  unfold Core.int64_half.
  intros Hvalid.
  apply andb_prop in Hvalid as [Hlow Hhigh].
  apply Z.leb_le in Hlow.
  apply Z.ltb_lt in Hhigh.
  lia.
Qed.

(**
  [wp_hseq_step_let] splits one [E.HSeq] inside [GoEffectsExt.wp] while
  immediately introducing [let]-bound continuation names so [open_seq] avoids
  scanning the remaining function AST with [set].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which enables strict typing checks.
  Takes [lv] ([nat]) which is the semantics extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [stmt1] ([E.stmt]) which is the head statement.
  Takes [stmt2] ([E.stmt]) which is the tail statement.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma wp_hseq_step_let prog specs panic_post strict lv invs
    stmt1 stmt2 post ret_post env heap :
  (let Kn :=
     fun env' heap' =>
       GoEffectsExt.wp prog specs panic_post strict lv invs stmt2 post ret_post
         env' heap' in
   let Kb := GoEffects.on_break post in
   let Kc := GoEffects.on_continue post in
   GoEffectsExt.wp prog specs panic_post strict lv invs stmt1
     (GoEffects.Posts Kn Kb Kc) ret_post env heap) ->
  GoEffectsExt.wp prog specs panic_post strict lv invs
    (E.HSeq stmt1 stmt2) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [fast_lia] clears large non-arithmetic hypotheses and continuation lets before
  invoking [lia] so arithmetic side-conditions run in milliseconds.
*)
Ltac fast_lia :=
  repeat match goal with
  | x := _ : E.env -> Memory.heap -> Prop |- _ => clear x
  | H : Memory.typed _ _ = true |- _ => clear H
  | H : E.types _ = _ |- _ => clear H
  | H : H.lookup _ _ = _ |- _ => clear H
  | H : SliceOps.hin _ _ _ _ |- _ => clear H
  | H : owned_or_nil _ _ |- _ => clear H
  | H : GoSlices.slice_reg _ _ _ |- _ => clear H
  | H : RecordValues.slice_register _ _ _ |- _ => clear H
  | H : SliceOps.elems_in _ _ _ |- _ => clear H
  | H : SliceOps.elements _ _ = _ |- _ => clear H
  | H : _ \/ (SliceOps.hdr_opt _ = None /\ _) |- _ => clear H
  | H : nth_error _ _ = Some _ |- _ => clear H
  | H : GoEffects.agree _ _ _ |- _ => clear H
  | H : (forall block : option nat,
           SliceOps.contents _ block = SliceOps.contents _ block) |- _ =>
      clear H
  | H : (forall ty fs b, SliceOps.contents _ b = SliceOps.contents _ b) |- _ =>
      clear H
  | H : (forall (index : nat) (obj : Memory.object),
           nth_error _ index = Some obj -> nth_error _ index = Some obj) |- _ =>
      clear H
  end;
  lia.

(**
  [eval_call_dispatch] resolves intrinsic call dispatch lookups on a concrete
  exported program in one [vm_compute] step per lookup.
*)
Ltac eval_call_dispatch :=
  repeat lazymatch goal with
  | |- context [SliceOps.slice_call ?prog ?id] =>
      first
      [ match goal with
        | H : SliceOps.slice_call prog id = _ |- _ => rewrite H
        end
      | let res := eval vm_compute in (SliceOps.slice_call prog id) in
        replace (SliceOps.slice_call prog id) with res by (vm_compute; reflexivity) ]
  | |- context [StringOps3.string_call ?prog ?id] =>
      first
      [ match goal with
        | H : StringOps3.string_call prog id = _ |- _ => rewrite H
        end
      | let res := eval vm_compute in (StringOps3.string_call prog id) in
        replace (StringOps3.string_call prog id) with res by (vm_compute; reflexivity) ]
  | |- context [StringOps2.string_call ?prog ?id] =>
      first
      [ match goal with
        | H : StringOps2.string_call prog id = _ |- _ => rewrite H
        end
      | let res := eval vm_compute in (StringOps2.string_call prog id) in
        replace (StringOps2.string_call prog id) with res by (vm_compute; reflexivity) ]
  | |- context [StringOps.string_call ?prog ?id] =>
      first
      [ match goal with
        | H : StringOps.string_call prog id = _ |- _ => rewrite H
        end
      | let res := eval vm_compute in (StringOps.string_call prog id) in
        replace (StringOps.string_call prog id) with res by (vm_compute; reflexivity) ]
  end;
  cbv iota.

(**
  [norm_w] normalises word validity checks, scalar validity checks, slice
  header projections, and local environment lookups in the current goal.
*)
Ltac norm_w :=
  repeat match goal with
  | |- context [H.lookup _ (H.update _ _ _)] =>
      rewrite GoEffects.lookup_update;
      cbn [String.eqb Ascii.eqb Bool.eqb]
  | |- context [Memory.value_valid (Memory.Leaf (Core.VBool _))] =>
      rewrite GoEffectsExt.value_valid_bool_ext
  | |- context [Memory.typed Memory.Interface (SliceOps.value_of _)] =>
      rewrite SliceOps.value_of_typed
  | |- context [Memory.value_valid (SliceOps.value_of _)] =>
      rewrite SliceOps.value_of_valid
  | |- context [Memory.value_valid (SliceOps.frozen _)] =>
      rewrite SliceOps.frozen_valid
  | |- context [Memory.typed Memory.Interface (SliceOps.frozen _)] =>
      rewrite SliceOps.frozen_typed
  | |- context [SliceOps.hdr_raw (SliceOps.value_of (SliceOps.Hdr (Some _) _ _ _))] =>
      rewrite hdr_raw_val;
      cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap]
  | |- context [andb true _] =>
      cbn [andb]
  | |- context [andb false _] =>
      cbn [andb]
  | |- context [Words.typed _ _] =>
      progress (unfold Words.typed;
                cbn [Words.kind_eqb Words.value_kind Words.value_integer andb])
  | |- context [Words.normalize Words.Uint32 _] =>
      rewrite rh_normalize_uint32_id by fast_lia
  | |- context [Words.normalize Words.Uint64 _] =>
      rewrite rh_normalize_uint64_id by fast_lia
  | |- context [Core.normalize64 _] =>
      rewrite Core.normalize64_identity
        by (unfold Core.signed64, Core.int64_half; fast_lia)
  | |- context [Words.value_validb (Words.Word Words.Uint32 0)] =>
      change (Words.value_validb (Words.Word Words.Uint32 0)) with true
  | |- context [Words.value_validb (Words.Word Words.Uint64 0)] =>
      change (Words.value_validb (Words.Word Words.Uint64 0)) with true
  | |- context [Words.value_validb (Words.Word Words.Uint32 _)] =>
      rewrite GoEffectsExt.value_validb_u32_of_bounds_ext by fast_lia
  | |- context [Words.value_validb (Words.Word Words.Uint64 _)] =>
      rewrite GoEffectsExt.value_validb_u64_of_bounds_ext by fast_lia
  | |- context [Memory.scalar_valid Core.TBool (Core.VBool ?b)] =>
      change (Memory.scalar_valid Core.TBool (Core.VBool b)) with true
  | |- context [Memory.scalar_valid Core.TInt (Core.VInt 0)] =>
      change (Memory.scalar_valid Core.TInt (Core.VInt 0)) with true
  | H : Memory.scalar_valid Core.TInt (Core.VInt ?z) = true |-
      context [Memory.scalar_valid Core.TInt (Core.VInt ?z)] =>
      rewrite H
  | |- context [Memory.scalar_valid Core.TInt (Core.VInt ?z)] =>
      rewrite (GoEffectsExt.scalar_valid_int64_ext z) by (unfold Core.int64_half; fast_lia)
  | |- context [Words.value_validb (Words.Word _ (Words.normalize _ _))] =>
      rewrite GoEffectsExt.value_valid_word_normalize_ext
  | |- context [Memory.value_valid (Memory.Leaf (Core.VInt (Core.normalize64 _)))] =>
      rewrite GoEffectsExt.value_valid_scalar64_ext
  end.

(**
  [twp_hskip_step] unfolds one [E.HSkip] statement inside [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma twp_hskip_step prog specs ranks level caller_meas invs meas
    post ret_post env heap :
  GoEffects.on_normal post env heap ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    E.HSkip post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [twp_hbreak_step] unfolds one [E.HBreak] statement inside
  [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma twp_hbreak_step prog specs ranks level caller_meas invs meas
    post ret_post env heap :
  GoEffects.on_break post env heap ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    E.HBreak post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [twp_hreturn_step] unfolds one [E.HReturn] statement inside
  [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [results] ([list E.expr]) which are the return expressions.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma twp_hreturn_step prog specs ranks level caller_meas invs meas
    results post ret_post env heap :
  match E.eval_values prog results env with
  | Some vals => ret_post vals heap
  | None      => True
  end ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    (E.HReturn results) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [twp_hassign_step] unfolds one [E.HAssign] statement inside
  [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [name] ([string]) which is the target local name.
  Takes [rhs] ([E.expr]) which is the right-hand side expression.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma twp_hassign_step prog specs ranks level caller_meas invs meas
    name rhs post ret_post env heap :
  GoEffectsExt.prim4 prog True false GoEffectsTotal.top_level
    (H.HAssign name (E.lower_expr prog env rhs)) post env heap ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    (E.HAssign name rhs) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [twp_hseq_step] unfolds one [E.HSeq] statement inside [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [stmt1] ([E.stmt]) which is the first statement.
  Takes [stmt2] ([E.stmt]) which is the second statement.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma twp_hseq_step prog specs ranks level caller_meas invs meas
    stmt1 stmt2 post ret_post env heap :
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas stmt1
    (GoEffects.Posts
       (fun env' heap' =>
          GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
            stmt2 post ret_post env' heap')
       (GoEffects.on_break post)
       (GoEffects.on_continue post))
    ret_post env heap ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    (E.HSeq stmt1 stmt2) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [twp_hif_step] unfolds one [E.HIf] statement inside [GoEffectsTotal.twp].

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [cond] ([E.expr]) which is the branch condition.
  Takes [then_stmt] ([E.stmt]) which is the true branch.
  Takes [else_stmt] ([E.stmt]) which is the false branch.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma twp_hif_step prog specs ranks level caller_meas invs meas
    cond then_stmt else_stmt post ret_post env heap :
  match E.eval_expr prog cond env with
  | Some (Memory.Leaf (Core.VBool true))  =>
      GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
        then_stmt post ret_post env heap
  | Some (Memory.Leaf (Core.VBool false)) =>
      GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
        else_stmt post ret_post env heap
  | _                                     => True
  end ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    (E.HIf cond then_stmt else_stmt) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [twp_hfor_step] unfolds one [E.HFor] loop inside [GoEffectsTotal.twp] using
  its registered loop invariant and decreasing measure.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [ranks] ([string -> GoEffectsTotal.rank]) which assigns call ranks.
  Takes [level] ([nat]) which is the current rank level.
  Takes [caller_meas] ([Z]) which is the caller measure.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [meas] ([GoEffectsTotal.measures]) which supplies loop measures.
  Takes [cond] ([E.expr]) which is the loop condition.
  Takes [body] ([E.stmt]) which is the loop body.
  Takes [step] ([E.stmt]) which is the post-iteration statement.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
*)
Lemma twp_hfor_step prog specs ranks level caller_meas invs meas
    cond body step post ret_post env heap :
  let inv := GoEffects.inv_lookup invs (E.HFor cond body step) in
  let loop_meas := GoEffectsTotal.meas_lookup meas (E.HFor cond body step) in
  inv env heap /\
  (forall env' heap',
     inv env' heap' ->
     GoEffects.agree (GoEffects.assigned (E.HFor cond body step)) env env' ->
     match E.eval_expr prog cond env' with
     | Some (Memory.Leaf (Core.VBool true))  =>
         0 <= loop_meas env' heap' /\
         GoEffectsTotal.twp prog specs ranks level caller_meas invs meas body
           (GoEffects.Posts
              (GoEffectsTotal.twp prog specs ranks level caller_meas invs meas step
                 (GoEffects.Posts
                    (fun env2 heap2 =>
                       inv env2 heap2 /\
                       loop_meas env2 heap2 < loop_meas env' heap')
                    (GoEffects.on_normal post)
                    (fun _ _ => False))
                 ret_post)
              (GoEffects.on_normal post)
              (GoEffectsTotal.twp prog specs ranks level caller_meas invs meas step
                 (GoEffects.Posts
                    (fun env2 heap2 =>
                       inv env2 heap2 /\
                       loop_meas env2 heap2 < loop_meas env' heap')
                    (GoEffects.on_normal post)
                    (fun _ _ => False))
                 ret_post))
           ret_post env' heap'
     | Some (Memory.Leaf (Core.VBool false)) =>
         GoEffects.on_normal post env' heap'
     | _                                     => True
     end) ->
  GoEffectsTotal.twp prog specs ranks level caller_meas invs meas
    (E.HFor cond body step) post ret_post env heap.
Proof.
  exact (fun proof => proof).
Qed.

(**
  [ssplit] repeatedly splits top-level conjunction goals.
*)
Ltac ssplit :=
  repeat match goal with
  | |- _ /\ _ => split
  end.

(**
  [open_seq] right-associates a [GoEffectsExt.wp] sequence and abstracts its
  normal, break, and continue continuations to keep simplification local.
*)
Ltac open_seq :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      simple apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  simple apply wp_hseq_step_let;
  let Kn := fresh "Kn" in
  let Kb := fresh "Kb" in
  let Kc := fresh "Kc" in
  intros Kn Kb Kc.

(**
  [close_seq] restores the continuation abstracted by [open_seq] and beta-reduces
  the resulting [GoEffectsExt.wp] goal.
*)
Ltac close_seq :=
  match goal with
  | Kn := (fun _ _ => GoEffectsExt.wp _ _ _ _ _ _ _ _ _ _ _),
    Kb := GoEffects.on_break _,
    Kc := GoEffects.on_continue _ |- _ =>
      subst Kn;
      try clear Kb;
      try clear Kc;
      cbv beta
  end.

(**
  [open_tseq] right-associates a [GoEffectsTotal.twp] sequence and abstracts its
  normal, break, and continue continuations.
*)
Ltac open_tseq :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply twp_hseq_assoc
  end;
  apply twp_hseq_step;
  let Kn := fresh "Kn" in
  let Kb := fresh "Kb" in
  let Kc := fresh "Kc" in
  match goal with
  | |- GoEffectsTotal.twp _ _ _ _ _ _ _ _ (GoEffects.Posts ?kn ?kb ?kc) _ _ _ =>
      set (Kn := kn);
      set (Kb := kb);
      set (Kc := kc)
  end.

(**
  [close_tseq] restores the continuation abstracted by [open_tseq] and
  beta-reduces the resulting [GoEffectsTotal.twp] goal.
*)
Ltac close_tseq :=
  match goal with
  | Kn := (fun _ _ => GoEffectsTotal.twp _ _ _ _ _ _ _ _ _ _ _ _),
    Kb := GoEffects.on_break _,
    Kc := GoEffects.on_continue _ |- _ =>
      subst Kn;
      try clear Kb;
      try clear Kc;
      cbv beta
  end.

(**
  [in_tseq] runs [tac] on the head statement of a [GoEffectsTotal.twp] sequence
  while keeping the tail continuation abstracted.

  Takes [tac] ([tactic]) which discharges the head statement step.
*)
Ltac in_tseq tac :=
  open_tseq;
  tac;
  close_tseq.

(**
  [wp_hcall_user_step] executes one user-defined [E.HCall] instruction by
  evaluating its arguments and preparing the callee in dedicated side goals
  without touching the remaining continuation.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which enables strict typing checks.
  Takes [lv] ([nat]) which is the semantics extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [dests] ([list string]) which are the result register names.
  Takes [callee] ([string]) which is the callee function name.
  Takes [args] ([list E.expr]) which are the call argument expressions.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [vals] ([list Memory.mem_value]) which are the evaluated arguments.
  Takes [fn] ([E.function]) which is the prepared callee function.
  Takes [rho0] ([E.env]) which is the callee's bound entry environment.
*)
Lemma wp_hcall_user_step prog specs panic_post strict lv invs dests callee args
    post ret_post env heap vals fn rho0 :
  SliceOps.slice_call prog callee = None ->
  StringOps3.string_call prog callee = None ->
  StringOps2.string_call prog callee = None ->
  StringOps.string_call prog callee = None ->
  E.eval_values prog args env = Some vals ->
  E.prepare_function prog callee [] vals = inl (fn, rho0) ->
  GoEffects.arity strict dests (E.function_results fn)
    (GoEffects.spec_pre (specs callee) rho0 heap /\
     forall rets heap',
       GoEffects.spec_post (specs callee) rho0 heap rets heap' ->
       GoEffects.ret_hyp strict (E.function_results fn) rets
         match GoEffectsExt.w_results lv dests rets env with
         | Some env' => GoEffects.on_normal post env' heap'
         | None      => GoEffects.stuck strict
         end) ->
  GoEffectsExt.wp prog specs panic_post strict lv invs
    (E.HCall dests callee args) post ret_post env heap.
Proof.
  intros Hsl Hstring_call_arith Hright_loop_valid Hstring_call_base Heval Hprep Hbody.
  cbn [GoEffectsExt.wp].
  rewrite Hsl, Hstring_call_arith, Hright_loop_valid, Hstring_call_base, Heval, Hprep.
  exact Hbody.
Qed.

(**
  [wp_hload_step] executes one [E.HLoad] instruction by discharging place
  resolution, heap load, and local assignment in dedicated side goals without
  touching the remaining continuation.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which enables strict typing checks.
  Takes [lv] ([nat]) which is the semantics extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [name] ([string]) which is the destination register name.
  Takes [loc] ([E.place]) which is the source heap place.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [addr] ([Memory.address]) which is the resolved heap address.
  Takes [val] ([Memory.mem_value]) which is the loaded value.
  Takes [env'] ([E.env]) which is the updated local environment.
*)
Lemma wp_hload_step prog specs panic_post strict lv invs name loc post ret_post
    env heap addr val env' :
  Nat.leb 4 lv = true ->
  H.resolve_place (E.heap_program prog) heap env (E.lower_place prog env loc) =
  H.Address addr ->
  Memory.load heap addr = Memory.Ok val ->
  StringOps4.assign_local name val env = Some env' ->
  GoEffects.on_normal post env' heap ->
  GoEffectsExt.wp prog specs panic_post strict lv invs
    (E.HLoad name loc) post ret_post env heap.
Proof.
  intros Hlv Hres Hload Hassign Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffectsExt.prim4, GoEffectsExt.hexec.
  rewrite Hlv.
  cbn [StringOps4.heap_execute].
  unfold H.with_place.
  rewrite Hres, Hload.
  unfold StringOps4.write_register.
  rewrite Hassign.
  exact Hpost.
Qed.

(**
  [wp_hstore_step] executes one [E.HStore] instruction by discharging RHS
  evaluation, place resolution, and heap store in dedicated side goals without
  touching the remaining continuation.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which enables strict typing checks.
  Takes [lv] ([nat]) which is the semantics extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [loc] ([E.place]) which is the destination heap place.
  Takes [rhs] ([E.expr]) which is the right-hand side expression.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [val] ([Memory.mem_value]) which is the evaluated RHS value.
  Takes [addr] ([Memory.address]) which is the resolved heap address.
  Takes [heap'] ([Memory.heap]) which is the updated heap.
*)
Lemma wp_hstore_step prog specs panic_post strict lv invs loc rhs post ret_post
    env heap val addr heap' :
  H.eval_expr (E.lower_expr prog env rhs) env = Some val ->
  H.resolve_place (E.heap_program prog) heap env (E.lower_place prog env loc) =
  H.Address addr ->
  Memory.store heap addr val = Memory.Ok heap' ->
  GoEffects.on_normal post env heap' ->
  GoEffectsExt.wp prog specs panic_post strict lv invs
    (E.HStore loc rhs) post ret_post env heap.
Proof.
  intros Heval Hres Hstore Hpost.
  cbn [GoEffectsExt.wp].
  unfold GoEffects.prim.
  cbn [H.execute].
  rewrite Heval.
  unfold H.with_place.
  rewrite Hres, Hstore.
  exact Hpost.
Qed.

(**
  [wp_hnumeric_step] evaluates a numeric instruction in three dedicated side
  goals so [cbn] and [norm_w] never traverse the remaining function AST.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which enables strict typing checks.
  Takes [lv] ([nat]) which is the semantics extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [name] ([string]) which is the destination register name.
  Takes [op] ([Numeric.operation]) which is the numeric operation.
  Takes [args] ([list E.expr]) which are the operand expressions.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [vals] ([list Memory.mem_value]) which are the evaluated operands.
  Takes [res] ([Memory.mem_value]) which is the numeric result value.
  Takes [env'] ([E.env]) which is the updated local environment.
*)
Lemma wp_hnumeric_step prog specs panic_post strict lv invs name op args
    post ret_post env heap vals res env' :
  E.eval_values prog args env = Some vals ->
  Numeric.eval op vals = Numeric.Result res ->
  H.assign_local name res env = Some env' ->
  GoEffects.on_normal post env' heap ->
  GoEffectsExt.wp prog specs panic_post strict lv invs
    (E.HNumeric name op args) post ret_post env heap.
Proof.
  intros Heval Hnum Hassign Hpost.
  cbn [GoEffectsExt.wp].
  rewrite Heval, Hnum, Hassign.
  exact Hpost.
Qed.

(**
  [eval_numeric_bin_u32] evaluates a binary [Words.Uint32] operation in one
  opaque step when both operands and the integer result are in 32-bit range.

  Takes [op] ([Operations.binary]) which is the binary operator.
  Takes [a] ([Z]) which is the first operand value.
  Takes [b] ([Z]) which is the second operand value.
*)
Lemma eval_numeric_bin_u32 op a b :
  0 <= a < 4294967296 ->
  0 <= b < 4294967296 ->
  0 <= Operations.binary_integer op a b < 4294967296 ->
  Numeric.eval (Numeric.Binary op)
    [Memory.WordValue (Words.Word Words.Uint32 a);
     Memory.WordValue (Words.Word Words.Uint32 b)] =
  Numeric.Result
    (Memory.WordValue (Words.Word Words.Uint32 (Operations.binary_integer op a b))).
Proof.
  intros Ha Hb Hr.
  unfold Numeric.eval, Numeric.lift_word, Operations.eval_binary,
         Operations.compatible, Words.of_Z, Words.kind_eqb,
         Words.value_kind, Words.value_integer.
  rewrite (GoEffectsExt.value_validb_u32_of_bounds_ext a (proj1 Ha) (proj2 Ha)).
  rewrite (GoEffectsExt.value_validb_u32_of_bounds_ext b (proj1 Hb) (proj2 Hb)).
  rewrite (rh_normalize_uint32_id _ Hr).
  reflexivity.
Qed.

(**
  [eval_numeric_bin_u64] evaluates a binary [Words.Uint64] operation in one
  opaque step when both operands and the integer result are in 64-bit range.

  Takes [op] ([Operations.binary]) which is the binary operator.
  Takes [a] ([Z]) which is the first operand value.
  Takes [b] ([Z]) which is the second operand value.
*)
Lemma eval_numeric_bin_u64 op a b :
  0 <= a < 18446744073709551616 ->
  0 <= b < 18446744073709551616 ->
  0 <= Operations.binary_integer op a b < 18446744073709551616 ->
  Numeric.eval (Numeric.Binary op)
    [Memory.WordValue (Words.Word Words.Uint64 a);
     Memory.WordValue (Words.Word Words.Uint64 b)] =
  Numeric.Result
    (Memory.WordValue (Words.Word Words.Uint64 (Operations.binary_integer op a b))).
Proof.
  intros Ha Hb Hr.
  unfold Numeric.eval, Numeric.lift_word, Operations.eval_binary,
         Operations.compatible, Words.of_Z, Words.kind_eqb,
         Words.value_kind, Words.value_integer.
  rewrite (GoEffectsExt.value_validb_u64_of_bounds_ext a (proj1 Ha) (proj2 Ha)).
  rewrite (GoEffectsExt.value_validb_u64_of_bounds_ext b (proj1 Hb) (proj2 Hb)).
  rewrite (rh_normalize_uint64_id _ Hr).
  reflexivity.
Qed.

(**
  [eval_numeric_cmp_u32] evaluates a [Words.Uint32] comparison in one opaque
  step when both operands are in 32-bit unsigned range.

  Takes [op] ([Operations.relation]) which is the comparison relation.
  Takes [a] ([Z]) which is the left operand value.
  Takes [b] ([Z]) which is the right operand value.
*)
Lemma eval_numeric_cmp_u32 op a b :
  0 <= a < 4294967296 ->
  0 <= b < 4294967296 ->
  Numeric.eval (Numeric.Compare op)
    [Memory.WordValue (Words.Word Words.Uint32 a);
     Memory.WordValue (Words.Word Words.Uint32 b)] =
  Numeric.Result
    (Memory.Leaf (Core.VBool
       (match op with
        | Operations.Eq => Z.eqb a b
        | Operations.Lt => Z.ltb a b
        | Operations.Le => Z.leb a b
        end))).
Proof.
  intros Ha Hb.
  unfold Numeric.eval, Operations.compare, Operations.compatible,
         Words.kind_eqb, Words.value_kind, Words.value_integer.
  rewrite (GoEffectsExt.value_validb_u32_of_bounds_ext a (proj1 Ha) (proj2 Ha)).
  rewrite (GoEffectsExt.value_validb_u32_of_bounds_ext b (proj1 Hb) (proj2 Hb)).
  reflexivity.
Qed.

(**
  [eval_numeric_cmp_u64] evaluates a [Words.Uint64] comparison in one opaque
  step when both operands are in 64-bit unsigned range.

  Takes [op] ([Operations.relation]) which is the comparison relation.
  Takes [a] ([Z]) which is the left operand value.
  Takes [b] ([Z]) which is the right operand value.
*)
Lemma eval_numeric_cmp_u64 op a b :
  0 <= a < 18446744073709551616 ->
  0 <= b < 18446744073709551616 ->
  Numeric.eval (Numeric.Compare op)
    [Memory.WordValue (Words.Word Words.Uint64 a);
     Memory.WordValue (Words.Word Words.Uint64 b)] =
  Numeric.Result
    (Memory.Leaf (Core.VBool
       (match op with
        | Operations.Eq => Z.eqb a b
        | Operations.Lt => Z.ltb a b
        | Operations.Le => Z.leb a b
        end))).
Proof.
  intros Ha Hb.
  unfold Numeric.eval, Operations.compare, Operations.compatible,
         Words.kind_eqb, Words.value_kind, Words.value_integer.
  rewrite (GoEffectsExt.value_validb_u64_of_bounds_ext a (proj1 Ha) (proj2 Ha)).
  rewrite (GoEffectsExt.value_validb_u64_of_bounds_ext b (proj1 Hb) (proj2 Hb)).
  reflexivity.
Qed.

(**
  [eval_numeric_conv_u32_u64] converts a bounded [Words.Uint32] value to
  [Words.Uint64] in one opaque step.

  Takes [a] ([Z]) which is the unsigned 32-bit value.
*)
Lemma eval_numeric_conv_u32_u64 a :
  0 <= a < 4294967296 ->
  Numeric.eval (Numeric.Convert (Numeric.Word32 Words.Uint64))
    [Memory.WordValue (Words.Word Words.Uint32 a)] =
  Numeric.Result (Memory.WordValue (Words.Word Words.Uint64 a)).
Proof.
  intros Ha.
  unfold Numeric.eval, Numeric.integer, Numeric.converted, Words.of_Z,
         Words.value_kind, Words.value_integer.
  rewrite (GoEffectsExt.value_validb_u32_of_bounds_ext a (proj1 Ha) (proj2 Ha)).
  rewrite (rh_normalize_uint64_id a ltac:(lia)).
  reflexivity.
Qed.

(**
  [eval_numeric_conv_int_u64] converts a non-negative signed 64-bit scalar
  integer to [Words.Uint64] in one opaque step.

  Takes [a] ([Z]) which is the signed 64-bit integer value.
*)
Lemma eval_numeric_conv_int_u64 a :
  0 <= a < 9223372036854775808 ->
  Numeric.eval (Numeric.Convert (Numeric.Word32 Words.Uint64))
    [Memory.Leaf (Core.VInt a)] =
  Numeric.Result (Memory.WordValue (Words.Word Words.Uint64 a)).
Proof.
  intros Ha.
  unfold Numeric.eval, Numeric.integer, Numeric.converted, Words.of_Z.
  rewrite GoEffectsExt.scalar_valid_int64_ext by (unfold Core.int64_half; lia).
  rewrite rh_normalize_uint64_id by lia.
  reflexivity.
Qed.

(**
  [eval_numeric_conv_u64_u32] narrows a [Words.Uint64] value within 32-bit
  range to [Words.Uint32] in one opaque step.

  Takes [a] ([Z]) which is the unsigned integer value.
*)
Lemma eval_numeric_conv_u64_u32 a :
  0 <= a < 4294967296 ->
  Numeric.eval (Numeric.Convert (Numeric.Word32 Words.Uint32))
    [Memory.WordValue (Words.Word Words.Uint64 a)] =
  Numeric.Result (Memory.WordValue (Words.Word Words.Uint32 a)).
Proof.
  intros Ha.
  unfold Numeric.eval, Numeric.integer, Numeric.converted, Words.of_Z,
         Words.value_kind, Words.value_integer.
  rewrite GoEffectsExt.value_validb_u64_of_bounds_ext by lia.
  rewrite rh_normalize_uint32_id by exact Ha.
  reflexivity.
Qed.

(**
  [eval_numeric_conv_u32_int] converts a [Words.Uint32] value to a signed
  64-bit scalar integer in one opaque step.

  Takes [a] ([Z]) which is the unsigned 32-bit value.
*)
Lemma eval_numeric_conv_u32_int a :
  0 <= a < 4294967296 ->
  Numeric.eval (Numeric.Convert Numeric.Scalar64)
    [Memory.WordValue (Words.Word Words.Uint32 a)] =
  Numeric.Result (Memory.Leaf (Core.VInt a)).
Proof.
  intros Ha.
  unfold Numeric.eval, Numeric.integer, Numeric.converted,
         Words.value_kind, Words.value_integer.
  rewrite GoEffectsExt.value_validb_u32_of_bounds_ext by lia.
  rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half; lia).
  reflexivity.
Qed.

(**
  [eval_numeric_conv_u64_int] converts a [Words.Uint64] value below
  [Core.int64_half] to a signed 64-bit scalar integer in one opaque step.

  Takes [a] ([Z]) which is the unsigned 64-bit value.
*)
Lemma eval_numeric_conv_u64_int a :
  0 <= a < 9223372036854775808 ->
  Numeric.eval (Numeric.Convert Numeric.Scalar64)
    [Memory.WordValue (Words.Word Words.Uint64 a)] =
  Numeric.Result (Memory.Leaf (Core.VInt a)).
Proof.
  intros Ha.
  unfold Numeric.eval, Numeric.integer, Numeric.converted,
         Words.value_kind, Words.value_integer.
  rewrite GoEffectsExt.value_validb_u64_of_bounds_ext by lia.
  rewrite Core.normalize64_identity by (unfold Core.signed64, Core.int64_half; lia).
  reflexivity.
Qed.

(**
  [wp_hif_eval] reduces the branch condition of [E.HIf] in a dedicated side
  goal so [cbn] never traverses the branch bodies or remaining continuation.

  Takes [prog] ([E.program]) which is the enclosing program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [panic_post] ([Prop]) which is the panic postcondition.
  Takes [strict] ([bool]) which enables strict typing checks.
  Takes [lv] ([nat]) which is the semantics extension level.
  Takes [invs] ([GoEffects.invariants]) which supplies loop invariants.
  Takes [cond] ([E.expr]) which is the branch condition.
  Takes [then_stmt] ([E.stmt]) which is the true branch.
  Takes [else_stmt] ([E.stmt]) which is the false branch.
  Takes [post] ([GoEffects.posts]) which is the statement postcondition.
  Takes [ret_post] ([list Memory.mem_value -> Memory.heap -> Prop]) which is
  the return postcondition.
  Takes [env] ([E.env]) which is the local environment.
  Takes [heap] ([Memory.heap]) which is the current heap.
  Takes [b] ([bool]) which is the evaluated boolean condition.
*)
Lemma wp_hif_eval prog specs panic_post strict lv invs cond then_stmt else_stmt
    post ret_post env heap b :
  E.eval_expr prog cond env = Some (Memory.Leaf (Core.VBool b)) ->
  (if b
   then GoEffectsExt.wp prog specs panic_post strict lv invs
          then_stmt post ret_post env heap
   else GoEffectsExt.wp prog specs panic_post strict lv invs
          else_stmt post ret_post env heap) ->
  GoEffectsExt.wp prog specs panic_post strict lv invs
    (E.HIf cond then_stmt else_stmt) post ret_post env heap.
Proof.
  intros Heval Hbody.
  cbn [GoEffectsExt.wp].
  rewrite Heval.
  destruct b; exact Hbody.
Qed.

(**
  [open_wp_if] opens the next [E.HIf] statement in [GoEffectsExt.wp] and
  evaluates only its condition expression without traversing branch bodies.
*)
Ltac open_wp_if :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      simple apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HIf _ _ _) _) _ _ _ _ =>
      simple apply wp_hseq_step; simple eapply wp_hif_eval
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HIf _ _ _) _ _ _ _ =>
      simple eapply wp_hif_eval
  end;
  [ cbn [E.eval_expr Core.eval_bin option_map H.lookup
         String.eqb Ascii.eqb Bool.eqb];
    norm_w;
    cbn [Core.eval_bin option_map Bool.eqb];
    reflexivity
  | cbv iota ].

(**
  [in_seq] runs [tac] on the head statement of a [GoEffectsExt.wp] sequence
  while keeping the tail continuation abstracted.

  Takes [tac] ([tactic]) which discharges the head statement step.
*)
Ltac in_seq tac :=
  open_seq;
  tac;
  close_seq.

(**
  [rw_iface_typed] rewrites interface typing and validity goals directly from
  in-context [Memory.typed Memory.Interface] hypotheses without backtracking.
*)
Ltac rw_iface_typed :=
  repeat lazymatch goal with
  | H : Memory.typed Memory.Interface ?val = true |-
      context [Memory.typed Memory.Interface ?val] =>
      rewrite H
  | H : Memory.typed Memory.Interface ?val = true |-
      context [Memory.value_valid ?val] =>
      rewrite (Memory.typed_value_valid Memory.Interface val H)
  end.

(**
  [rw_iface_typed_unfolded] discharges unfolded interface typing checks inside
  small boolean typing goals such as [Memory.typed] on records.
*)
Ltac rw_iface_typed_unfolded :=
  rw_iface_typed;
  repeat match goal with
  | H : Memory.typed Memory.Interface ?val = true |- context [?val] =>
      let H' := fresh "Hti" in
      let H'' := fresh "Hti2" in
      pose proof H as H';
      cbn [Memory.typed] in H';
      pose proof H' as H'';
      cbn [Memory.value_valid] in H'';
      first [ rewrite H'' | rewrite H' ];
      clear H' H''
  end.

(**
  [prove_rec_typed] discharges a [Memory.typed] goal on a concrete struct
  record value using in-context bounds, scalar validity, and interface typing.
*)
Ltac prove_rec_typed :=
  cbn [Memory.typed Memory.value_valid Words.typed Words.kind_eqb
       Words.value_kind Words.value_integer String.eqb Ascii.eqb
       Bool.eqb andb];
  repeat lazymatch goal with
  | |- context [Words.value_validb (Words.Word Words.Uint32 0)] =>
      change (Words.value_validb (Words.Word Words.Uint32 0)) with true
  | |- context [Words.value_validb (Words.Word Words.Uint64 0)] =>
      change (Words.value_validb (Words.Word Words.Uint64 0)) with true
  | |- context [Words.value_validb (Words.Word Words.Uint32 ?x)] =>
      match goal with
      | H : 0 <= x < 4294967296 |- _ =>
          rewrite (GoEffectsExt.value_validb_u32_of_bounds_ext x (proj1 H) (proj2 H))
      end
  | |- context [Words.value_validb (Words.Word Words.Uint64 ?x)] =>
      match goal with
      | H : 0 <= x < 18446744073709551616 |- _ =>
          rewrite (GoEffectsExt.value_validb_u64_of_bounds_ext x (proj1 H) (proj2 H))
      end
  | |- context [Memory.scalar_valid Core.TInt (Core.VInt 0)] =>
      change (Memory.scalar_valid Core.TInt (Core.VInt 0)) with true
  | |- context [Memory.scalar_valid Core.TInt (Core.VInt ?z)] =>
      match goal with
      | H : Memory.scalar_valid Core.TInt (Core.VInt z) = true |- _ =>
          rewrite H
      | H : -9223372036854775808 <= z < 9223372036854775808 |- _ =>
          rewrite (GoEffectsExt.scalar_valid_int64_ext z ltac:(unfold Core.int64_half; lia))
      end
  | |- context [Memory.scalar_valid Core.TBool (Core.VBool ?b)] =>
      change (Memory.scalar_valid Core.TBool (Core.VBool b)) with true
  end;
  rw_iface_typed_unfolded;
  cbn [andb];
  first [ reflexivity | norm_w; reflexivity ].

(**
  [step_wp_load_place] discharges the place-resolution side goal of
  [wp_hload_step] for an object allocated at the tail of the heap.

  Takes [prog] ([E.program]) which is the enclosing exported program.
*)
Ltac step_wp_load_place prog :=
  cbn [E.lower_place];
  unfold E.lower_expr;
  cbn [E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb];
  try lazymatch goal with
  | |- context [H.lookup _ (H.update _ _ _)] => norm_w
  end;
  cbn [H.resolve_place H.eval_expr E.heap_program H.types];
  match goal with H : E.types prog = _ |- _ => rewrite H end;
  cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
  lazymatch goal with
  | |- context [Memory.type_at (?h ++ [Memory.Object ?ty ?obj_val])%list
                  (Memory.Addr (S (List.length ?h)) [])] =>
      let Hrec := fresh "Hrec_cur" in
      first
      [ match goal with
        | H : Memory.typed ty obj_val = true |- _ => pose proof H as Hrec
        end
      | assert (Hrec : Memory.typed ty obj_val = true) by prove_rec_typed ];
      rewrite (type_at_snoc h ty obj_val [] Hrec);
      cbn [Memory.type_path];
      rewrite (Memory.type_equal_refl ty);
      cbv iota;
      unfold H.checked_address, Memory.field_address, Memory.address_at;
      cbv zeta beta iota;
      repeat lazymatch goal with
      | |- context [Memory.load (h ++ [Memory.Object ty obj_val])%list _] =>
          cbn [Memory.append_address app];
          rewrite (load_snoc h ty obj_val _ Hrec);
          cbn [Memory.read_path Memory.child_read Memory.field_read
               String.eqb Ascii.eqb Bool.eqb Memory.bind];
          cbv zeta beta iota
      end;
      cbn [Memory.append_address app];
      reflexivity
  end.

(**
  [step_wp_load_val] discharges the [Memory.load] side goal of [wp_hload_step]
  for an object allocated at the tail of the heap.
*)
Ltac step_wp_load_val :=
  lazymatch goal with
  | |- Memory.load (?h ++ [Memory.Object ?ty ?obj_val])%list _ = _ =>
      let Hrec := fresh "Hrec_cur" in
      first
      [ match goal with
        | H : Memory.typed ty obj_val = true |- _ => pose proof H as Hrec
        end
      | assert (Hrec : Memory.typed ty obj_val = true) by prove_rec_typed ];
      rewrite (load_snoc h ty obj_val _ Hrec);
      cbn [Memory.read_path Memory.child_read Memory.field_read
           String.eqb Ascii.eqb Bool.eqb Memory.bind];
      reflexivity
  end.

(**
  [step_wp_load_assign] discharges the [StringOps4.assign_local] side goal of
  [wp_hload_step].
*)
Ltac step_wp_load_assign :=
  cbn [StringOps4.assign_local H.lookup H.update String.eqb
       Ascii.eqb Bool.eqb];
  first
  [ reflexivity
  | cbn [Memory.value_valid Words.value_kind Words.value_integer];
    norm_w;
    rw_iface_typed;
    cbv iota;
    cbn [StringOps4.H.same_shape Control.same_shape Words.kind_eqb Words.value_kind];
    norm_w;
    cbn [orb andb];
    reflexivity ].

(**
  [step_wp_basic] symbolically executes one basic statement in [GoEffectsExt.wp],
  handling skip, assignment, numeric operations, [#slice.len], allocation,
  store, and load.
*)
Ltac step_wp_basic :=
  cbv beta;
  repeat lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HSeq _ _) _) _ _ _ _ =>
      apply GoEffectsExt.wp_hseq_assoc_ext
  end;
  lazymatch goal with
  | |- GoEffectsExt.wp _ _ _ _ _ _ E.HSkip _ _ _ _ =>
      apply wp_hskip_step;
      cbn [GoEffects.on_normal];
      cbv beta
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq E.HSkip _) _ _ _ _ =>
      apply wp_hseq_step;
      apply wp_hskip_step;
      cbn [GoEffects.on_normal];
      cbv beta
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HAssign _ _) _ _ _ _ =>
      apply wp_hassign_step;
      unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
      cbn [StringOps4.heap_execute E.eval_expr
           StringOps4.H.eval_expr Core.eval_bin option_map Nat.leb
           H.lookup H.update String.eqb Ascii.eqb
           Bool.eqb Memory.value_valid Words.value_kind Words.value_integer];
      norm_w;
      cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
      unfold StringOps4.write_register;
      cbn [StringOps4.assign_local H.lookup H.update
           String.eqb Ascii.eqb Bool.eqb Memory.value_valid];
      rw_iface_typed;
      cbn [StringOps4.H.same_shape Control.same_shape Words.kind_eqb Words.value_kind];
      norm_w;
      cbn [orb andb GoEffects.on_normal];
      cbv beta
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HAssign _ _) _) _ _ _ _ =>
      in_seq ltac:(
        apply wp_hassign_step;
        unfold GoEffectsExt.prim4, GoEffectsExt.hexec, E.lower_expr;
        cbn [StringOps4.heap_execute E.eval_expr
             StringOps4.H.eval_expr Core.eval_bin option_map Nat.leb
             H.lookup H.update String.eqb Ascii.eqb
             Bool.eqb Memory.value_valid Words.value_kind Words.value_integer];
        norm_w;
        cbn [StringOps4.heap_execute StringOps4.H.eval_expr];
        unfold StringOps4.write_register;
        cbn [StringOps4.assign_local H.lookup H.update
             String.eqb Ascii.eqb Bool.eqb Memory.value_valid];
        rw_iface_typed;
        cbn [StringOps4.H.same_shape Control.same_shape Words.kind_eqb Words.value_kind];
        norm_w;
        cbn [orb andb GoEffects.on_normal])
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HNumeric _ _ _) _) _ _ _ _ =>
      first
      [ simple apply wp_hseq_step;
        simple eapply wp_hnumeric_step;
        [ cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb];
          reflexivity
        | lazymatch goal with
          | |- Numeric.eval (Numeric.Binary _)
                 [Memory.WordValue (Words.Word Words.Uint64 _); _] = _ =>
              apply eval_numeric_bin_u64;
              [ fast_lia | fast_lia | cbn [Operations.binary_integer]; fast_lia ]
          | |- Numeric.eval (Numeric.Binary _)
                 [Memory.WordValue (Words.Word Words.Uint32 _); _] = _ =>
              apply eval_numeric_bin_u32;
              [ fast_lia | fast_lia | cbn [Operations.binary_integer]; fast_lia ]
          | |- Numeric.eval (Numeric.Compare _)
                 [Memory.WordValue (Words.Word Words.Uint64 _); _] = _ =>
              apply eval_numeric_cmp_u64; [fast_lia | fast_lia]
          | |- Numeric.eval (Numeric.Compare _)
                 [Memory.WordValue (Words.Word Words.Uint32 _); _] = _ =>
              apply eval_numeric_cmp_u32; [fast_lia | fast_lia]
          | |- Numeric.eval (Numeric.Convert (Numeric.Word32 Words.Uint64))
                 [Memory.WordValue (Words.Word Words.Uint32 _)] = _ =>
              apply eval_numeric_conv_u32_u64; fast_lia
          | |- Numeric.eval (Numeric.Convert (Numeric.Word32 Words.Uint64))
                 [Memory.Leaf (Core.VInt _)] = _ =>
              apply eval_numeric_conv_int_u64; fast_lia
          | |- Numeric.eval (Numeric.Convert (Numeric.Word32 Words.Uint32))
                 [Memory.WordValue (Words.Word Words.Uint64 _)] = _ =>
              apply eval_numeric_conv_u64_u32; fast_lia
          | |- Numeric.eval (Numeric.Convert Numeric.Scalar64)
                 [Memory.WordValue (Words.Word Words.Uint32 _)] = _ =>
              apply eval_numeric_conv_u32_int; fast_lia
          | |- Numeric.eval (Numeric.Convert Numeric.Scalar64)
                 [Memory.WordValue (Words.Word Words.Uint64 _)] = _ =>
              apply eval_numeric_conv_u64_int; fast_lia
          end
        | cbn [Operations.binary_integer H.assign_local H.lookup H.update
               String.eqb Ascii.eqb Bool.eqb];
          first
          [ reflexivity
          | cbn [H.same_shape Control.same_shape Words.kind_eqb Words.value_kind
                 Words.value_integer Memory.value_valid];
            norm_w; cbn [andb orb]; reflexivity ]
        | cbn [GoEffects.on_normal]; cbv beta ]
      | in_seq ltac:(
          cbn [GoEffectsExt.wp E.eval_values E.eval_expr H.lookup
               String.eqb Ascii.eqb Bool.eqb];
          unfold Numeric.eval, Numeric.lift_word, Numeric.integer,
                 Numeric.converted, Operations.eval_binary, Operations.compare,
                 Operations.compatible, Operations.shift,
                 Operations.shift_integer, Operations.binary_integer,
                 Words.of_Z, Words.kind_eqb, Words.value_kind,
                 Words.value_integer;
          cbv beta iota;
          repeat match goal with
          | H : Memory.scalar_valid Core.TInt (Core.VInt ?z) = true |-
              context [Memory.scalar_valid Core.TInt (Core.VInt ?z)] =>
              rewrite H;
              try match goal with
              | _ : -9223372036854775808 <= z < 9223372036854775808 |- _ => idtac
              | _ => pose proof (scalar_valid_int_range z H)
              end
          end;
          cbv iota;
          norm_w;
          cbn [Z.ltb Z.leb Z.eqb Z.compare Pos.compare Pos.compare_cont
               andb orb H.assign_local H.lookup H.update
               String.eqb Ascii.eqb Bool.eqb Memory.value_valid
               GoEffects.on_normal];
          norm_w;
          cbv iota;
          cbn [GoEffects.on_normal]) ]
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HCall [_] "#slice.len" _) _) _ _ _ _ =>
      in_seq ltac:(
        cbn [GoEffectsExt.wp E.eval_values E.eval_expr
             H.lookup String.eqb Ascii.eqb Bool.eqb];
        eval_call_dispatch;
        unfold GoEffectsExt.swp5;
        intro;
        cbn [SliceOps.eval SliceOps.hdr_raw GoEffectsExt.w_results Nat.leb
             StringOps4.assign_results StringOps4.assign_local H.lookup
             H.update String.eqb Ascii.eqb Bool.eqb];
        unfold SliceOps.vint;
        cbn [Memory.value_valid];
        norm_w;
        cbn [GoEffects.on_normal])
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HAllocate _ _) _) _ _ _ _ =>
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
            | let ts := eval vm_compute in (E.types prog) in
              let Ht := fresh "Hprog_types" in
              assert (Ht : E.types prog = ts) by (vm_compute; reflexivity);
              rewrite Ht ]
        end;
        cbn [H.write_register H.lookup String.eqb Ascii.eqb Bool.eqb Memory.allocate
             H.assign_local H.update];
        lazymatch goal with
        | |- context [Memory.zero ?ty] =>
            let zero_val := eval vm_compute in (Memory.zero ty) in
            replace (Memory.zero ty) with zero_val by (vm_compute; reflexivity);
            let Hrec := fresh "Hrec_t" in
            assert (Hrec : Memory.typed ty zero_val = true) by (vm_compute; reflexivity)
        end;
        cbn [StringOps4.H.same_shape Control.same_shape
             Memory.value_valid GoEffects.on_normal])
  | |- GoEffectsExt.wp _ _ _ _ _ _ (E.HSeq (E.HStore _ _) _) _ _ _ _ =>
      in_seq ltac:(
        cbn [GoEffectsExt.wp];
        unfold GoEffects.prim;
        cbn [E.lower_place];
        unfold E.lower_expr;
        cbn [E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb];
        try lazymatch goal with
        | |- context [H.lookup _ (H.update _ _ _)] => norm_w
        end;
        cbn [H.execute H.eval_expr];
        unfold H.with_place;
        cbn [H.resolve_place H.eval_expr E.heap_program H.types];
        lazymatch goal with
        | |- context [E.types ?prog] =>
            first
            [ match goal with
              | H : E.types prog = _ |- _ => rewrite H
              end
            | let ts := eval vm_compute in (E.types prog) in
              let Ht := fresh "Hprog_types" in
              assert (Ht : E.types prog = ts) by (vm_compute; reflexivity);
              rewrite Ht ]
        end;
        cbn [H.lookup String.eqb Ascii.eqb Bool.eqb];
        lazymatch goal with
        | |- context [Memory.type_at (?h ++ [Memory.Object ?ty ?old_val])%list
                        (Memory.Addr (S (List.length ?h)) [])] =>
            let Hrec := fresh "Hrec_old" in
            first
            [ match goal with
              | H : Memory.typed ty old_val = true |- _ =>
                  rename H into Hrec
              end
            | assert (Hrec : Memory.typed ty old_val = true) by prove_rec_typed ];
            rewrite (type_at_snoc h ty old_val [] Hrec);
            cbn [Memory.type_path];
            rewrite (Memory.type_equal_refl ty);
            cbv iota;
            unfold H.checked_address, Memory.field_address, Memory.address_at;
            cbv zeta beta iota;
            repeat lazymatch goal with
            | |- context [Memory.load (h ++ [Memory.Object ty old_val])%list _] =>
                cbn [Memory.append_address app];
                rewrite (load_snoc h ty old_val _ Hrec);
                cbn [Memory.read_path Memory.child_read Memory.field_read
                     String.eqb Ascii.eqb Bool.eqb Memory.bind];
                cbv zeta beta iota
            end;
            lazymatch goal with
            | |- context [Memory.store _ (Memory.Addr (S (List.length h)) ?path) ?new_val] =>
                let wr := eval cbn [Memory.write_path Memory.child_write Memory.field_write
                                    Memory.child_read Memory.field_read option_map
                                    String.eqb Ascii.eqb Bool.eqb Memory.bind]
                          in (Memory.write_path old_val path new_val) in
                lazymatch wr with
                | Memory.Ok ?written =>
                    let Hnew := fresh "Hrec_t" in
                    assert (Hnew : Memory.typed ty written = true) by prove_rec_typed;
                    rewrite (store_snoc h ty old_val path new_val written Hrec eq_refl Hnew);
                    cbv iota;
                    clear Hrec
                end
            end
        end;
        cbn [GoEffects.on_normal])
  | |- GoEffectsExt.wp ?prog _ _ _ _ _ (E.HSeq (E.HLoad _ _) _) _ _ _ _ =>
      first
      [ match goal with H : E.types prog = _ |- _ => idtac end
      | let ts := eval vm_compute in (E.types prog) in
        let Ht := fresh "Hprog_types" in
        assert (Ht : E.types prog = ts) by (vm_compute; reflexivity) ];
      simple apply wp_hseq_step;
      simple eapply wp_hload_step;
      [ reflexivity
      | step_wp_load_place prog
      | step_wp_load_val
      | step_wp_load_assign
      | cbn [GoEffects.on_normal]; cbv beta ]
  end.

(**
  [open_prep_fn] unpacks an [E.prepare_function] hypothesis into the initial
  local environment and parameter type-matching witness.

  Takes [prep_hyp] ([ident]) which names the [E.prepare_function] hypothesis.
  Takes [vm_hyp] ([ident]) which names the resulting [H.values_match] witness.
*)
Ltac open_prep_fn prep_hyp vm_hyp :=
  unfold E.prepare_function in prep_hyp;
  first
  [ match type of prep_hyp with
    | context [H.lookup ?id (E.functions ?prog)] =>
        match goal with
        | Hfn : H.lookup id (E.functions prog) = Some _ |- _ =>
            rewrite Hfn in prep_hyp
        end
    end
  | repeat match type of prep_hyp with
    | context [GoEffects.program ?body] =>
        unfold body in prep_hyp;
        cbn [GoEffects.program GoSlices.mk_func] in prep_hyp
    | context [E.functions ?prog] =>
        unfold prog in prep_hyp;
        cbn [E.functions H.lookup String.eqb Ascii.eqb Bool.eqb] in prep_hyp
    end;
    cbn [E.functions H.lookup String.eqb Ascii.eqb Bool.eqb] in prep_hyp ];
  match type of prep_hyp with
  | context [E.function_metadata_valid ?prog ?func] =>
      first
      [ match goal with
        | Hm : E.function_metadata_valid prog func = true |- _ =>
            rewrite Hm in prep_hyp
        end
      | replace (E.function_metadata_valid prog func) with true in prep_hyp
          by (vm_compute; reflexivity) ]
  end;
  cbn [E.captures E.parameters List.map List.length Nat.eqb snd] in prep_hyp;
  replace (H.values_match [] []) with true in prep_hyp by reflexivity;
  cbn -[H.values_match] in prep_hyp;
  match type of prep_hyp with
  | context [H.values_match ?vals ?tys] =>
      destruct (H.values_match vals tys) eqn:vm_hyp; [| discriminate]
  end;
  unfold H.values_match in vm_hyp;
  cbn [andb] in vm_hyp;
  inversion prep_hyp;
  subst;
  clear prep_hyp.

(**
  [prep_call] simplifies an [E.prepare_function] goal down to its argument
  [H.values_match] check.
*)
Ltac prep_call :=
  unfold E.prepare_function;
  first
  [ match goal with
    | |- context [H.lookup ?id (E.functions ?prog)] =>
        match goal with
        | Hfn : H.lookup id (E.functions prog) = Some _ |- _ =>
            rewrite Hfn
        end
    end
  | repeat match goal with
    | |- context [GoEffects.program ?body] =>
        unfold body;
        cbn [GoEffects.program GoSlices.mk_func]
    | |- context [E.functions ?prog] =>
        unfold prog;
        cbn [E.functions H.lookup String.eqb Ascii.eqb Bool.eqb]
    end;
    cbn [E.functions H.lookup String.eqb Ascii.eqb Bool.eqb] ];
  match goal with
  | |- context [E.function_metadata_valid ?prog ?func] =>
      first
      [ match goal with
        | Hm : E.function_metadata_valid prog func = true |- _ =>
            rewrite Hm
        end
      | replace (E.function_metadata_valid prog func) with true
          by (vm_compute; reflexivity) ]
  end;
  cbn [E.captures E.parameters List.map List.length Nat.eqb snd];
  replace (H.values_match [] []) with true by reflexivity;
  cbn [H.bind_parameters app List.combine List.map fst snd andb E.function_results].

(**
  [prove_internal_lookup_vc] discharges the verification condition of an
  internal [lookupSplitSlabBytes] callee against [internal_lookup_spec].
*)
Ltac prove_internal_lookup_vc :=
  unfold GoEffectsExt.fn_vc_h;
  try match goal with
  | Hs : ?sp "lookupSplitSlabBytes" = internal_lookup_spec |- _ => rewrite Hs
  end;
  cbn [E.parameters E.function_results E.body E.result_slots
       String.eqb Ascii.eqb Bool.eqb];
  split; [reflexivity |];
  intros args vals env0 Hargs Hprep heap Hpre;
  cbn [GoEffects.arg_values] in Hargs;
  destruct (H.lookup "offsets" args) as [voff |] eqn:Hvoff;
    cbn in Hargs; [| discriminate];
  destruct (H.lookup "data" args) as [vdat |] eqn:Hvdat;
    cbn in Hargs; [| discriminate];
  destruct (H.lookup "count" args) as [vcnt |] eqn:Hvcnt;
    cbn in Hargs; [| discriminate];
  destruct (H.lookup "reference" args) as [vref |] eqn:Hvref;
    cbn in Hargs; [| discriminate];
  destruct (H.lookup "offsets16" args) as [vo16 |] eqn:Hoffsets_u16_lookup;
    cbn in Hargs; [| discriminate];
  injection Hargs as <-;
  let Hvalues_match := fresh "Hvalues_match" in
  open_prep_fn Hprep Hvalues_match;
  repeat match type of Hvalues_match with
  | (_ && _)%bool = true => apply andb_prop in Hvalues_match as [? Hvalues_match]
  end;
  destruct Hpre as
    (vo0 & vd0 & cnt & ref & o16 &
     Hoffsets_entry & Hdata_entry & Hcount_entry & Hreference_entry & Hoffsets_u16_entry &
     Hon_o & Hon_d & Hcnt_r & Href_r);
  rewrite Hvoff in Hoffsets_entry; injection Hoffsets_entry as <-;
  rewrite Hvdat in Hdata_entry; injection Hdata_entry as <-;
  rewrite Hvcnt in Hcount_entry; injection Hcount_entry as ->;
  rewrite Hvref in Hreference_entry; injection Hreference_entry as ->;
  rewrite Hoffsets_u16_lookup in Hoffsets_u16_entry; injection Hoffsets_u16_entry as ->;
  open_seq;
  cbn [GoEffectsExt.wp E.eval_values E.eval_expr
       H.lookup String.eqb Ascii.eqb Bool.eqb];
  eval_call_dispatch;
  unfold GoEffectsExt.swp5;
  intros g1;
  destruct (own_owned_or_nil g1 heap voff Hon_o)
    as (voff' & h1 & -> & Hoffsets_owned_after_offsets &
        Hoffsets_elems_after_offsets & Hcontents_after_first_own &
        Hslots_after_first_own);
  cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
       StringOps4.assign_local H.lookup H.update
       String.eqb Ascii.eqb Bool.eqb];
  rewrite (same_shape_interface voff voff'
             (proj1 (proj1 Hon_o)) (proj1 (proj1 Hoffsets_owned_after_offsets)));
  cbn [orb GoEffects.on_normal];
  close_seq;
  open_seq;
  cbn [GoEffectsExt.wp E.eval_values E.eval_expr
       H.lookup String.eqb Ascii.eqb Bool.eqb];
  eval_call_dispatch;
  unfold GoEffectsExt.swp5;
  intros g2;
  destruct (own_owned_or_nil g2 h1 vdat
              (owned_or_nil_contents heap h1 vdat Hcontents_after_first_own Hon_d))
    as (vdat' & h2 & -> & Hdata_owned_after_data & Hdata_elems_after_data &
        Hcontents_after_second_own & Hslots_after_second_own);
  assert (Hoffsets_owned_after_data : owned_or_nil h2 voff')
    by (apply (owned_or_nil_contents h1 h2 voff'
                 Hcontents_after_second_own Hoffsets_owned_after_offsets));
  cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
       StringOps4.assign_local H.lookup H.update
       String.eqb Ascii.eqb Bool.eqb];
  rewrite (same_shape_interface vdat vdat'
             (proj1 (proj1 Hon_d)) (proj1 (proj1 Hdata_owned_after_data)));
  cbn [orb GoEffects.on_normal];
  close_seq;
  assert (Hcontents_after_own_pair : forall block,
            SliceOps.contents h2 block = SliceOps.contents heap block)
    by (intros block;
        rewrite Hcontents_after_second_own, Hcontents_after_first_own;
        reflexivity);
  assert (Hslots_after_own_pair : forall idx obj,
            nth_error heap idx = Some obj -> nth_error h2 idx = Some obj)
    by (intros idx obj Hindex; apply Hslots_after_second_own, Hslots_after_first_own, Hindex);
  assert (Hoffsets_elems_after_data : SliceOps.elements h2 (SliceOps.hdr_raw voff') =
                   SliceOps.elements heap (SliceOps.hdr_raw voff))
    by (unfold SliceOps.elements in *;
        rewrite Hcontents_after_second_own;
        exact Hoffsets_elems_after_offsets);
  assert (Hdata_elems_after_own_pair : SliceOps.elements h2 (SliceOps.hdr_raw vdat') =
                    SliceOps.elements heap (SliceOps.hdr_raw vdat))
    by (rewrite Hdata_elems_after_data;
        unfold SliceOps.elements;
        rewrite Hcontents_after_first_own;
        reflexivity);
  assert (Hlen_o : List.length (SliceOps.elements heap (SliceOps.hdr_raw voff)) =
                   SliceOps.len (SliceOps.hdr_raw voff'))
    by (rewrite <- Hoffsets_elems_after_data;
        apply elements_length_eq;
        exact (proj1 Hoffsets_owned_after_data));
  assert (Hlen_d : List.length (SliceOps.elements heap (SliceOps.hdr_raw vdat)) =
                   SliceOps.len (SliceOps.hdr_raw vdat'))
    by (rewrite <- Hdata_elems_after_own_pair;
        apply elements_length_eq;
        exact (proj1 Hdata_owned_after_data));
  destruct (proj1 Hoffsets_owned_after_data) as (Hto & Hle_o & Hlt_o & Hcap_o & _),
           (proj1 Hdata_owned_after_data) as (Htd & Hle_d & Hlt_d & Hcap_d & _);
  unfold Core.int64_half in Hlt_o, Hlt_d;
  let close_nil :=
    repeat progress (first [ step_wp_basic | open_wp_if ]);
    first [ apply wp_hseq_step; apply wp_hreturn_step | apply wp_hreturn_step ];
    cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb
         GoEffects.ret_post GoEffects.arity GoEffects.spec_post H.values_match];
    split;
    [ reflexivity
    | intros ? ? ? ? ? E1 E2 E3 E4 E5;
      rewrite Hvoff in E1; injection E1 as <-;
      rewrite Hvdat in E2; injection E2 as <-;
      rewrite Hvcnt in E3; injection E3 as <-;
      rewrite Hvref in E4; injection E4 as <-;
      rewrite Hoffsets_u16_lookup in E5; injection E5 as <-;
      exists (Memory.InterfaceValue None);
      ssplit;
      try reflexivity;
      try exact (owned_or_nil_nil h2);
      try exact Hcontents_after_own_pair;
      try exact Hslots_after_own_pair;
      unfold lookup_split_model;
      rewrite ?Hlen_o, ?Hlen_d;
      repeat match goal with
      | p := SliceOps.decode_le _ _ |- _ => fold p
      end;
      repeat match goal with
      | |- context [?x =? ?y] =>
          first
          [ rewrite (proj2 (Z.eqb_eq x y) ltac:(lia))
          | rewrite (proj2 (Z.eqb_neq x y) ltac:(lia)) ]
      | |- context [?x <? ?y] =>
          first
          [ rewrite (proj2 (Z.ltb_lt x y) ltac:(lia))
          | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) ]
      end;
      reflexivity ] in
  repeat progress step_wp_basic;
  open_wp_if;
  destruct (Z.eqb_spec ref 0) as [-> | Href_nz];
  [ repeat progress step_wp_basic; close_nil |];
  repeat progress step_wp_basic;
  open_wp_if;
  destruct (Z.ltb_spec cnt ref) as [Hgt | Hle];
  [ repeat progress step_wp_basic; close_nil |];
  repeat progress step_wp_basic;
  open_wp_if;
  destruct o16;
  repeat progress step_wp_basic; open_wp_if;
  match goal with
  | |- context [if (?a <? ?b) then _ else _] => destruct (Z.ltb_spec a b)
  end;
  [ repeat progress step_wp_basic; close_nil
  |
  | repeat progress step_wp_basic; close_nil
  | ];
  (repeat progress step_wp_basic;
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
           by (symmetry; rewrite !andb_true_iff, !Z.leb_le; lia)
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
                h2 (SliceOps.hdr_raw voff') _ _ _ Hle_o Hcap_o ltac:(lia));
     cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap];
     norm_w;
     match goal with
     | |- context [Nat.leb ?w ?l] =>
         replace (Nat.leb w l) with true
           by (symmetry; apply Nat.leb_le; cbn [SliceOps.endian_size]; lia)
     end;
     unfold SliceOps.decode_endian; cbn [SliceOps.endian_word_kind
          GoEffectsExt.w_results Nat.leb StringOps4.assign_results
          StringOps4.assign_local H.lookup H.update
          String.eqb Ascii.eqb Bool.eqb];
     match goal with
     | |- context [SliceOps.decode_le ?w ?bs] =>
         let pair := fresh "pair" in
         let Hseg := fresh "Hseg" in
         assert (Hseg : bs =
                   SliceOps.take_bytes (SliceOps.endian_size w)
                     (SliceOps.segment
                        (Z.to_nat
                           ((ref - 1) *
                            (if match w with SliceOps.EW32 => true | _ => false end
                             then 2 else 4)))
                        (SliceOps.endian_size w)
                        (SliceOps.elements heap (SliceOps.hdr_raw voff))))
           by (rewrite <- Hoffsets_elems_after_data;
               unfold SliceOps.elements;
               f_equal;
               replace (Z.to_nat _ - Z.to_nat _)%nat with (SliceOps.endian_size w)
                 by (cbn; lia);
               apply segment_sub;
               cbn;
               lia);
         rewrite Hseg;
         cbn [SliceOps.endian_size];
         match goal with
         | |- context [SliceOps.decode_le w ?rhs] =>
             lazymatch w with
             | SliceOps.EW32 => pose proof (decode_le32_range rhs)
             | SliceOps.EW64 => pose proof (decode_le64_range rhs)
             end;
             set (pair := SliceOps.decode_le w rhs) in *
         end;
         try (pose proof (WordBits.land_range pair 65535 ltac:(lia));
              pose proof (shiftr_16_u32 pair ltac:(lia)));
         try (pose proof (WordBits.land_range pair 4294967295 ltac:(lia));
              pose proof (shiftr_32_u64 pair ltac:(lia)))
     end;
     norm_w;
     cbn [Memory.value_valid GoEffects.on_normal];
     norm_w;
     cbn [GoEffects.on_normal]);
   repeat progress step_wp_basic;
   open_wp_if;
   match goal with
   | |- context [if (?e <? ?s) then _ else _] => destruct (Z.ltb_spec e s)
   end;
   [ repeat progress step_wp_basic; close_nil
   | repeat progress step_wp_basic;
     open_wp_if;
     match goal with
     | |- context [if (?l <? ?e) then _ else _] => destruct (Z.ltb_spec l e)
     end;
     [ repeat progress step_wp_basic; close_nil
     | repeat progress step_wp_basic;
       let Hron := fresh "Hron" in
       let Hrlc := fresh "Hrlc" in
       let Hrel := fresh "Hrel" in
       open_seq;
       cbn [GoEffectsExt.wp E.eval_values E.eval_expr
            H.lookup String.eqb Ascii.eqb Bool.eqb];
       eval_call_dispatch;
       unfold GoEffectsExt.swp5;
       intro;
       cbn [SliceOps.eval];
       match goal with
       | |- context [((0 <=? ?a) && (?a <=? ?b) && (?b <=? ?b) && (?b <=? ?c))%bool] =>
           replace ((0 <=? a) && (a <=? b) && (b <=? b) && (b <=? c))%bool
             with true
             by (symmetry; rewrite !andb_true_iff, !Z.leb_le; lia)
       end;
       match goal with
       | |- context [SliceOps.value_of
                       (SliceOps.reslice (SliceOps.hdr_raw vdat')
                          (Z.to_nat ?s) (Z.to_nat ?e) (Z.to_nat ?e))] =>
           destruct (owned_or_nil_reslice h2 vdat' s e Hdata_owned_after_data
                       ltac:(lia) ltac:(lia)) as (Hron & Hrlc & Hrel)
       end;
       cbn [GoEffectsExt.w_results Nat.leb StringOps4.assign_results
            StringOps4.assign_local H.lookup H.update
            String.eqb Ascii.eqb Bool.eqb];
       try rewrite (Memory.typed_value_valid _ _ (proj1 (proj1 Hron)));
       cbn [GoEffects.on_normal];
       close_seq;
       first [ apply wp_hseq_step; apply wp_hreturn_step | apply wp_hreturn_step ];
       cbn [E.eval_values E.eval_expr H.lookup String.eqb Ascii.eqb Bool.eqb
            GoEffects.ret_post GoEffects.arity GoEffects.spec_post];
       unfold H.values_match;
       cbn [andb];
       rewrite (proj1 (proj1 Hron));
       split;
       [ reflexivity
       | intros ? ? ? ? ? E1 E2 E3 E4 E5;
         rewrite Hvoff in E1; injection E1 as <-;
         rewrite Hvdat in E2; injection E2 as <-;
         rewrite Hvcnt in E3; injection E3 as <-;
         rewrite Hvref in E4; injection E4 as <-;
         rewrite Hoffsets_u16_lookup in E5; injection E5 as <-;
         eexists;
         ssplit;
         try reflexivity;
         try exact Hron;
         try exact Hrlc;
         try exact Hcontents_after_own_pair;
         try exact Hslots_after_own_pair;
         rewrite Hrel, Hdata_elems_after_own_pair;
         unfold lookup_split_model;
         rewrite ?Hlen_o, ?Hlen_d;
         repeat match goal with
         | p := SliceOps.decode_le _ _ |- _ => fold p
         end;
         repeat match goal with
         | |- context [?x =? ?y] =>
             first
             [ rewrite (proj2 (Z.eqb_eq x y) ltac:(lia))
             | rewrite (proj2 (Z.eqb_neq x y) ltac:(lia)) ]
         | |- context [?x <? ?y] =>
             first
             [ rewrite (proj2 (Z.ltb_lt x y) ltac:(lia))
             | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) ]
         end;
         reflexivity ] ] ]).

(**
  [lookup_split_slab_bytes_fn] records the exported [E.function] definition of
  [lookupSplitSlabBytes] shared across all string-key search subjects.
*)
Definition lookup_split_slab_bytes_fn : E.function :=
  {|
    E.signature_id := "lookupSplitSlabBytes";
    E.captures := [];
    E.parameters := [
      ("offsets", Memory.Interface);
      ("data", Memory.Interface);
      ("count", Memory.Word Words.Uint32);
      ("reference", Memory.Word Words.Uint32);
      ("offsets16", Memory.Scalar Core.TBool)
    ];
    E.function_results := [Memory.Interface];
    E.result_slots := [None];
    E.body := E.HSeq
      (E.HSeq
        (E.HCall ["offsets"] "#slice.own" [E.ERegister "offsets"])
        (E.HCall ["data"] "#slice.own" [E.ERegister "data"]))
      (E.HSeq
        (E.HSeq
          (E.HSeq
            (E.HNumeric
              "#t0"
              (Numeric.Compare Operations.Eq)
              [
                E.ERegister "reference";
                E.EValue (Memory.WordValue (Words.Word Words.Uint32 0%Z))
              ])
            (E.HSeq
              (E.HAssign "#t2" (E.ERegister "#t0"))
              (E.HIf
                (E.ERegister "#t2")
                E.HSkip
                (E.HSeq
                  (E.HNumeric
                    "#t1"
                    (Numeric.Compare Operations.Lt)
                    [E.ERegister "count"; E.ERegister "reference"])
                  (E.HAssign "#t2" (E.ERegister "#t1"))))))
          (E.HIf
            (E.ERegister "#t2")
            (E.HReturn [E.EValue (Memory.InterfaceValue None)])
            E.HSkip))
        (E.HSeq
          (E.HSeq
            (E.HSeq
              (E.HNumeric
                "#t3"
                (Numeric.Binary Operations.Sub)
                [
                  E.ERegister "reference";
                  E.EValue (Memory.WordValue (Words.Word Words.Uint32 1%Z))
                ])
              (E.HNumeric
                "#t4"
                (Numeric.Convert (Numeric.Word32 Words.Uint64))
                [E.ERegister "#t3"]))
            (E.HAssign "idx" (E.ERegister "#t4")))
          (E.HSeq
            (E.HIf
              (E.ERegister "offsets16")
              (E.HSeq
                (E.HSeq
                  (E.HNumeric
                    "#t5"
                    (Numeric.Binary Operations.Mul)
                    [
                      E.ERegister "idx";
                      E.EValue (Memory.WordValue (Words.Word Words.Uint64 2%Z))
                    ])
                  (E.HAssign "pos" (E.ERegister "#t5")))
                (E.HSeq
                  (E.HSeq
                    (E.HSeq
                      (E.HSeq
                        (E.HNumeric
                          "#t6"
                          (Numeric.Binary Operations.Add)
                          [
                          E.ERegister "pos";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4%Z))
                          ])
                        (E.HSeq
                          (E.HCall ["#t7"] "#slice.len" [E.ERegister "offsets"])
                          (E.HNumeric
                          "#t8"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t7"])))
                      (E.HNumeric
                        "#t9"
                        (Numeric.Compare Operations.Lt)
                        [E.ERegister "#t8"; E.ERegister "#t6"]))
                    (E.HIf
                      (E.ERegister "#t9")
                      (E.HReturn [E.EValue (Memory.InterfaceValue None)])
                      E.HSkip))
                  (E.HSeq
                    (E.HSeq
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HNumeric
                          "#t10"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "pos"])
                          (E.HSeq
                          (E.HNumeric
                          "#t11"
                          (Numeric.Binary Operations.Add)
                          [
                          E.ERegister "pos";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4%Z))
                          ])
                          (E.HNumeric
                          "#t12"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "#t11"])))
                          (E.HCall
                          ["#t13"]
                          "#slice.slice"
                          [E.ERegister "offsets"; E.ERegister "#t10"; E.ERegister "#t12"]))
                        (E.HCall ["#t14"] "#slice.get_le32" [E.ERegister "#t13"]))
                      (E.HAssign "pair" (E.ERegister "#t14")))
                    (E.HSeq
                      (E.HSeq
                        (E.HSeq
                          (E.HNumeric
                          "#t15"
                          (Numeric.Binary Operations.And)
                          [
                          E.ERegister "pair";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint32 65535%Z))
                          ])
                          (E.HNumeric
                          "#t16"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t15"]))
                        (E.HAssign "start" (E.ERegister "#t16")))
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HNumeric
                          "#t17"
                          (Numeric.Shift Operations.Right)
                          [E.ERegister "pair"; E.EValue (Memory.Leaf (Core.VInt 16%Z))])
                          (E.HNumeric
                          "#t18"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t17"]))
                          (E.HAssign "end" (E.ERegister "#t18")))
                        (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HNumeric
                          "#t19"
                          (Numeric.Compare Operations.Lt)
                          [E.ERegister "end"; E.ERegister "start"])
                          (E.HSeq
                          (E.HAssign "#t23" (E.ERegister "#t19"))
                          (E.HIf
                          (E.ERegister "#t23")
                          E.HSkip
                          (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HCall ["#t20"] "#slice.len" [E.ERegister "data"])
                          (E.HNumeric
                          "#t21"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t20"]))
                          (E.HNumeric
                          "#t22"
                          (Numeric.Compare Operations.Lt)
                          [E.ERegister "#t21"; E.ERegister "end"]))
                          (E.HAssign "#t23" (E.ERegister "#t22"))))))
                          (E.HIf
                          (E.ERegister "#t23")
                          (E.HReturn [E.EValue (Memory.InterfaceValue None)])
                          E.HSkip))
                          (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HNumeric
                          "#t24"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "start"])
                          (E.HSeq
                          (E.HNumeric
                          "#t25"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "end"])
                          (E.HNumeric
                          "#t26"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "end"])))
                          (E.HCall
                          ["#t27"]
                          "#slice.slice3"
                          [
                          E.ERegister "data";
                          E.ERegister "#t24";
                          E.ERegister "#t25";
                          E.ERegister "#t26"
                          ]))
                          (E.HReturn [E.ERegister "#t27"]))))))))
              E.HSkip)
            (E.HSeq
              (E.HSeq
                (E.HNumeric
                  "#t28"
                  (Numeric.Binary Operations.Mul)
                  [
                    E.ERegister "idx";
                    E.EValue (Memory.WordValue (Words.Word Words.Uint64 4%Z))
                  ])
                (E.HAssign "pos#1" (E.ERegister "#t28")))
              (E.HSeq
                (E.HSeq
                  (E.HSeq
                    (E.HSeq
                      (E.HNumeric
                        "#t29"
                        (Numeric.Binary Operations.Add)
                        [
                          E.ERegister "pos#1";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 8%Z))
                        ])
                      (E.HSeq
                        (E.HCall ["#t30"] "#slice.len" [E.ERegister "offsets"])
                        (E.HNumeric
                          "#t31"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t30"])))
                    (E.HNumeric
                      "#t32"
                      (Numeric.Compare Operations.Lt)
                      [E.ERegister "#t31"; E.ERegister "#t29"]))
                  (E.HIf
                    (E.ERegister "#t32")
                    (E.HReturn [E.EValue (Memory.InterfaceValue None)])
                    E.HSkip))
                (E.HSeq
                  (E.HSeq
                    (E.HSeq
                      (E.HSeq
                        (E.HSeq
                          (E.HNumeric
                          "#t33"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "pos#1"])
                          (E.HSeq
                          (E.HNumeric
                          "#t34"
                          (Numeric.Binary Operations.Add)
                          [
                          E.ERegister "pos#1";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 8%Z))
                          ])
                          (E.HNumeric
                          "#t35"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "#t34"])))
                        (E.HCall
                          ["#t36"]
                          "#slice.slice"
                          [E.ERegister "offsets"; E.ERegister "#t33"; E.ERegister "#t35"]))
                      (E.HCall ["#t37"] "#slice.get_le64" [E.ERegister "#t36"]))
                    (E.HAssign "pair#1" (E.ERegister "#t37")))
                  (E.HSeq
                    (E.HSeq
                      (E.HNumeric
                        "#t38"
                        (Numeric.Binary Operations.And)
                        [
                          E.ERegister "pair#1";
                          E.EValue (Memory.WordValue (Words.Word Words.Uint64 4294967295%Z))
                        ])
                      (E.HAssign "start#1" (E.ERegister "#t38")))
                    (E.HSeq
                      (E.HSeq
                        (E.HNumeric
                          "#t39"
                          (Numeric.Shift Operations.Right)
                          [E.ERegister "pair#1"; E.EValue (Memory.Leaf (Core.VInt 32%Z))])
                        (E.HAssign "end#1" (E.ERegister "#t39")))
                      (E.HSeq
                        (E.HSeq
                          (E.HSeq
                          (E.HNumeric
                          "#t40"
                          (Numeric.Compare Operations.Lt)
                          [E.ERegister "end#1"; E.ERegister "start#1"])
                          (E.HSeq
                          (E.HAssign "#t44" (E.ERegister "#t40"))
                          (E.HIf
                          (E.ERegister "#t44")
                          E.HSkip
                          (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HCall ["#t41"] "#slice.len" [E.ERegister "data"])
                          (E.HNumeric
                          "#t42"
                          (Numeric.Convert (Numeric.Word32 Words.Uint64))
                          [E.ERegister "#t41"]))
                          (E.HNumeric
                          "#t43"
                          (Numeric.Compare Operations.Lt)
                          [E.ERegister "#t42"; E.ERegister "end#1"]))
                          (E.HAssign "#t44" (E.ERegister "#t43"))))))
                          (E.HIf
                          (E.ERegister "#t44")
                          (E.HReturn [E.EValue (Memory.InterfaceValue None)])
                          E.HSkip))
                        (E.HSeq
                          (E.HSeq
                          (E.HSeq
                          (E.HNumeric
                          "#t45"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "start#1"])
                          (E.HSeq
                          (E.HNumeric
                          "#t46"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "end#1"])
                          (E.HNumeric
                          "#t47"
                          (Numeric.Convert Numeric.Scalar64)
                          [E.ERegister "end#1"])))
                          (E.HCall
                          ["#t48"]
                          "#slice.slice3"
                          [
                          E.ERegister "data";
                          E.ERegister "#t45";
                          E.ERegister "#t46";
                          E.ERegister "#t47"
                          ]))
                          (E.HReturn [E.ERegister "#t48"])))))))))))
  |}.

(**
  [internal_lookup_vc_generic] proves the verification condition of
  [lookup_split_slab_bytes_fn] once for any program exporting that callee with
  standard slice intrinsics and [internal_lookup_spec].

  Takes [prog] ([E.program]) which is the enclosing exported program.
  Takes [specs] ([string -> GoEffects.spec]) which supplies callee specs.
  Takes [invs] ([string -> E.env -> Memory.heap -> GoEffects.invariants]) which
  supplies loop invariants.
*)
Lemma internal_lookup_vc_generic
    (prog : E.program) (specs : string -> GoEffects.spec) invs :
  H.lookup "lookupSplitSlabBytes" (E.functions prog) = Some lookup_split_slab_bytes_fn ->
  E.function_metadata_valid prog lookup_split_slab_bytes_fn = true ->
  SliceOps.slice_call prog "#slice.own" = Some SliceOps.Own ->
  SliceOps.slice_call prog "#slice.len" = Some SliceOps.Len ->
  SliceOps.slice_call prog "#slice.slice" = Some SliceOps.Slice ->
  SliceOps.slice_call prog "#slice.slice3" = Some SliceOps.Slice3 ->
  SliceOps.slice_call prog "#slice.get_le32" = Some (SliceOps.GetEndian false SliceOps.EW32) ->
  SliceOps.slice_call prog "#slice.get_le64" = Some (SliceOps.GetEndian false SliceOps.EW64) ->
  specs "lookupSplitSlabBytes" = internal_lookup_spec ->
  GoEffectsExt.fn_vc_h prog specs False true 5 invs
    "lookupSplitSlabBytes" lookup_split_slab_bytes_fn.
Proof.
  intros Hfn_lk Hmeta_lk Hsc_own Hsc_len Hsc_slice Hslice_three_index
         Hslice_get_le_word Hslice_get_le_dword Hspec_lk.
  unfold lookup_split_slab_bytes_fn in Hfn_lk, Hmeta_lk |- *.
  prove_internal_lookup_vc.
Qed.

(**
  [solve_internal_lookup_vc] discharges the verification condition of an
  internal [lookupSplitSlabBytes] callee by instantiating
  [internal_lookup_vc_generic].
*)
Ltac solve_internal_lookup_vc :=
  apply internal_lookup_vc_generic;
  [ ..
  | unfold EntryHeap.with_entry;
    cbn [GoEffects.entry GoSlices.mk_func String.eqb Ascii.eqb Bool.eqb];
    reflexivity ];
  vm_compute; reflexivity.

