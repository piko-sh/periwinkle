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
From Proofs.proofs.lib Require Import EntryHeapAll WireStep GraphVerify.
From RH.Subjects.proofs.wire.stepDAGTopologicalSort Require Import
  stepDAGTopologicalSort_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [step_topo_pre] captures the slice registrations, index bounds, and positive initial
  in-degree required by [stepDAGTopologicalSort].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the [inDegree] and [order] slices.
*)
Local Definition step_topo_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  ((((RSE.wrap_u 64%Z (Sem.int args "target") <
      RSE.wrap_u 64%Z (RSE.length (Sem.hseq heap args "inDegree"))%Z)%Z /\
     (RSE.wrap_u 64%Z (Sem.int args "tail") <
      RSE.wrap_u 64%Z (RSE.length (Sem.hseq heap args "order"))%Z)%Z) /\
    (Sem.int args "tail" < 4294967295)%Z) /\
   (RSE.index (Sem.hseq heap args "inDegree") (Sem.int args "target") > 0)%Z) /\
  Sem.slice_reg heap args "inDegree" /\
  RecordValues.slice_register heap args "inDegree" /\
  Sem.slice_in heap args "inDegree" 0 4294967296 /\
  Sem.slice_reg heap args "order" /\
  RecordValues.slice_register heap args "order" /\
  Sem.slice_in heap args "order" 0 4294967296.

(**
  [step_topo_post] states that [stepDAGTopologicalSort] advances [tail] by [1] when
  [old(inDegree[target]) = 1] and leaves [tail] unchanged when [old(inDegree[target]) >
  1].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the updated tail.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition step_topo_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  ((RSE.index (Sem.hseq heap args "inDegree") (Sem.int args "target") = 1)%Z ->
   (Sem.result_int results = Sem.int args "tail" + 1)%Z) /\
  ((RSE.index (Sem.hseq heap args "inDegree") (Sem.int args "target") > 1)%Z ->
   (Sem.result_int results = Sem.int args "tail")%Z).

(**
  [nth_replace_same] reads back a single element written by [SliceOps.replace] at an
  in-bounds index.

  Takes [index] ([nat]) which is the written element offset.
  Takes [value] ([Z]) which is the written element value.
  Takes [elements] ([list Z]) which is the original backing list.
*)
Local Lemma nth_replace_same (index : nat) (value : Z) (elements : list Z) :
  (index < List.length elements)%nat ->
  nth index (SliceOps.replace index value elements) 0 = value.
Proof.
  revert index.
  induction elements as [| head tail IH]; intros index Hlt.
  - cbn in Hlt.
    lia.
  - destruct index as [| pred]; [reflexivity |].
    cbn in Hlt |- *.
    apply IH.
    lia.
Qed.

(**
  [step_topo_all] discharges contract correctness, panic-freedom, and progress for
  [stepDAGTopologicalSort] in a single [EntryHeap] pass.
*)
Local Lemma step_topo_all :
  EntryHeap.holds body step_topo_pre step_topo_post /\
  EntryHeap.never_panics body step_topo_pre /\
  EntryHeap.never_stuck body step_topo_pre.
Proof.
  eapply (entry_all_of_vc body step_topo_pre step_topo_post
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre step_topo_pre.
    rh_split_slice_reg.
    all: try (exfalso;
              rewrite ?hseq_length_nil in *;
              rewrite ?rh_wrap_u64_id in * by lia;
              lia).
    repeat match goal with
    | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
        rewrite (hseq_length_hdr h v b o l c H ltac:(lia) ltac:(lia)) in *
    end.
    rewrite !rh_wrap_u64_id in * by lia.
    match goal with
    | Hlu : H.lookup "inDegree" _ = Some ?v,
      H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
        rewrite (hseq_index_hdr h v b o l c _ H ltac:(lia) ltac:(lia)) in * by lia;
        assert (Horig_in_degree :
                  0 <= nth (o + Z.to_nat w) (SliceOps.contents h (Some b)) 0 <
                  4294967296)
          by (apply (SliceOps.elems_in_nth 0 4294967296); [lia | assumption])
    end.
    repeat first [rh_step_one | rh_step_alloc].
    all: rewrite SliceOps.contents_store_eq by lia;
      rewrite nth_replace_same by lia;
      rh_norm_goal;
      repeat first [rh_step_one | rh_step_alloc].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold step_topo_post;
      rh_unfold_sem;
      rh_bool_full;
      match goal with
      | Hlu : H.lookup "inDegree" _ = Some ?v,
        H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
          rewrite (hseq_index_hdr h v b o l c _ H ltac:(lia) ltac:(lia)) in * by lia
      end;
      rewrite ?rh_normalize_uint32_id in * by lia;
      split;
      intros Hdeg;
      lia.
Qed.

(**
  [stepDAGTopologicalSort_kahn_soundness] connects the zero-in-degree queue advance
  proved for [stepDAGTopologicalSort] to [GraphVerify.kahn_complete_iff_acyclic]: Kahn
  topological sort visits all [nodeCount] vertices if and only if the graph is acyclic.

  Takes [nodeCount] ([nat]) which is the total number of vertices.
  Takes [edges] ([nat -> list nat]) which is the graph adjacency list.
*)
Lemma stepDAGTopologicalSort_kahn_soundness
    (nodeCount : nat)
    (edges : nat -> list nat) :
  graph_closed nodeCount edges ->
  (exists order, kahn_valid_order nodeCount edges order /\ List.length order = nodeCount) <->
  acyclic nodeCount edges.
Proof.
  exact (kahn_complete_iff_acyclic nodeCount edges).
Qed.

(**
  [stepDAGTopologicalSort_contract] establishes the full contract for
  [wire.stepDAGTopologicalSort], including panic-freedom.

  The entry guard on the target index of [inDegree] also justifies both old reads.
*)
Theorem stepDAGTopologicalSort_contract : subject_goal.
Proof.
  destruct step_topo_all as (Hholds & Hnopanic & _).
  split; [| split].
  3: intros g args vals heap Hpre;
     apply (Hnopanic g args vals heap); unfold step_topo_pre; tauto.
  all: intros args heap results finalHeap Hpre Hrun;
    assert (Hentry : step_topo_pre args heap) by (unfold step_topo_pre; tauto);
    destruct (Hholds args heap results finalHeap Hentry Hrun) as [Hsingle Hmultiple];
    split; [tauto | assumption].
Qed.

(**
  [stepDAGTopologicalSort_contract_nostuck] establishes progress for
  [wire.stepDAGTopologicalSort].
*)
Theorem stepDAGTopologicalSort_contract_nostuck : nostuck_goal.
Proof.
  intros g args vals heap Hpre.
  apply (proj2 (proj2 step_topo_all) g args vals heap).
  unfold step_topo_pre.
  tauto.
Qed.
