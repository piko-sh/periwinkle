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

From Stdlib Require Import Arith PeanoNat ZArith List Bool Lia.
Import ListNotations.

Section GraphBasics.

  (**
    [vertex_count] is the number of vertices in the directed graph, indexed from [0] to
    [vertex_count - 1].
  *)
  Variable vertex_count : nat.

  (**
    [adjacency] maps each vertex index to its list of outgoing neighbour indices.
  *)
  Variable adjacency : nat -> list nat.

  (**
    [edge] holds when [v] appears in the outgoing adjacency list of [u].

    Takes [u] ([nat]) which is the source vertex.
    Takes [v] ([nat]) which is the target vertex.
  *)
  Definition edge (u v : nat) : Prop :=
    In v (adjacency u).

  (**
    [graph_closed] holds when every outgoing edge from a vertex below [vertex_count]
    targets a vertex strictly below [vertex_count].
  *)
  Definition graph_closed : Prop :=
    forall u v, u < vertex_count -> edge u v -> v < vertex_count.

  (**
    [walk] witnesses a directed walk of [k] edges from [u] to [v] staying within
    vertices below [vertex_count].

    Takes [u] ([nat]) which is the starting vertex.
    Takes [v] ([nat]) which is the ending vertex.
    Takes [k] ([nat]) which is the number of edges traversed.
  *)
  Inductive walk : nat -> nat -> nat -> Prop :=
    (**
      [walk_nil] forms a zero-edge walk from an in-bounds vertex to itself.
    *)
    | walk_nil : forall u,
        u < vertex_count ->
        walk u u 0

    (**
      [walk_cons] prepends a directed edge from [u] to [w] onto a walk from [w] to [v].
    *)
    | walk_cons : forall u w v k,
        u < vertex_count ->
        edge u w ->
        walk w v k ->
        walk u v (S k).

  (**
    [acyclic] holds when no vertex below [vertex_count] has a non-empty directed walk
    back to itself.
  *)
  Definition acyclic : Prop :=
    forall u k, k >= 1 -> ~ walk u u k.

  (**
    [strict_topo_order] holds when every edge increases the rank function [rank_order].

    Takes [rank_order] ([nat -> nat]) which assigns a topological rank to each vertex.
  *)
  Definition strict_topo_order (rank_order : nat -> nat) : Prop :=
    forall u v, u < vertex_count -> edge u v -> rank_order u < rank_order v.

  (**
    [forward_only] specialises [strict_topo_order] to the identity rank, matching
    single-vertex-type Periwinkle wire DAGs.
  *)
  Definition forward_only : Prop :=
    forall u v, u < vertex_count -> edge u v -> u < v.

  (**
    [walk_strict_topo_lt] shows that any non-empty walk strictly increases a strict
    topological ranking.

    Takes [rank_order] ([nat -> nat]) which is a strict topological ranking.
    Takes [u] ([nat]) which is the starting vertex.
    Takes [v] ([nat]) which is the ending vertex.
    Takes [k] ([nat]) which is the walk length.
  *)
  Lemma walk_strict_topo_lt :
    forall rank_order u v k,
      strict_topo_order rank_order ->
      walk u v k ->
      (k = 0 /\ u = v) \/ (k >= 1 /\ rank_order u < rank_order v).
  Proof.
    intros rank_order u v k Hord Hw.
    induction Hw as [u Hu | u w v k Hu Hedge Hrest IH].
    - left.
      split; reflexivity.
    - right.
      split; [lia |].
      pose proof (Hord u w Hu Hedge) as Huw.
      destruct IH as [[Hk Heq] | [Hk Hwv]].
      + subst w.
        exact Huw.
      + lia.
  Qed.

  (**
    [strict_topo_order_acyclic] proves that a strict topological ranking rules out all
    directed cycles.

    Takes [rank_order] ([nat -> nat]) which is a strict topological ranking.
  *)
  Theorem strict_topo_order_acyclic :
    forall rank_order,
      strict_topo_order rank_order ->
      acyclic.
  Proof.
    intros rank_order Hord u k Hk Hw.
    pose proof (walk_strict_topo_lt rank_order u u k Hord Hw) as Hres.
    destruct Hres as [[Hz _] | [_ Hlt]]; lia.
  Qed.

  (**
    [forward_only_acyclic] proves that a forward-only single-type wire DAG is acyclic.
  *)
  Theorem forward_only_acyclic :
    forward_only ->
    acyclic.
  Proof.
    intros Hfwd.
    apply (strict_topo_order_acyclic (fun x => x)).
    exact Hfwd.
  Qed.

  (**
    [walk_app] concatenates two directed walks.

    Takes [u] ([nat]) which is the start vertex.
    Takes [w] ([nat]) which is the midpoint vertex.
    Takes [v] ([nat]) which is the end vertex.
    Takes [k1] ([nat]) which is the first walk length.
    Takes [k2] ([nat]) which is the second walk length.
  *)
  Lemma walk_app :
    forall u w v k1 k2,
      walk u w k1 ->
      walk w v k2 ->
      walk u v (k1 + k2).
  Proof.
    intros u w v k1 k2 H1 H2.
    induction H1 as [u Hu | u x w k1 Hu Hedge Hrest IH].
    - exact H2.
    - simpl.
      apply walk_cons with (w := x); [exact Hu | exact Hedge |].
      exact (IH H2).
  Qed.

  (**
    [walk_snoc] appends a single edge to the end of a directed walk.

    Takes [u] ([nat]) which is the start vertex.
    Takes [w] ([nat]) which is the penultimate vertex.
    Takes [v] ([nat]) which is the final vertex.
    Takes [k] ([nat]) which is the prefix walk length.
  *)
  Lemma walk_snoc :
    forall u w v k,
      walk u w k ->
      w < vertex_count ->
      edge w v ->
      v < vertex_count ->
      walk u v (S k).
  Proof.
    intros u w v k Hw HwN Hedge HvN.
    replace (S k) with (k + 1) by lia.
    eapply walk_app; [exact Hw |].
    eapply walk_cons; [exact HwN | exact Hedge | apply walk_nil; exact HvN].
  Qed.

  (**
    [walk_vertices_lt] shows every vertex along a walk lies below [vertex_count].

    Takes [u] ([nat]) which is the start vertex.
    Takes [v] ([nat]) which is the end vertex.
    Takes [k] ([nat]) which is the walk length.
  *)
  Lemma walk_vertices_lt :
    forall u v k,
      walk u v k ->
      u < vertex_count /\ v < vertex_count.
  Proof.
    intros u v k Hw.
    induction Hw as [u Hu | u w v k Hu _ _ [HwN HvN]].
    - split; exact Hu.
    - split; [exact Hu | exact HvN].
  Qed.

  (**
    [walk_list] records the explicit list of vertices visited by a walk.

    Takes [vs] ([list nat]) which is the non-empty vertex sequence.
  *)
  Inductive walk_list : list nat -> Prop :=
    (**
      [wl_single] forms a one-vertex walk list for any in-bounds vertex.
    *)
    | wl_single : forall u,
        u < vertex_count ->
        walk_list [u]

    (**
      [wl_cons] prepends an in-bounds vertex [u] with an edge to [w] onto a walk list
      starting at [w].
    *)
    | wl_cons : forall u w rest,
        u < vertex_count ->
        edge u w ->
        walk_list (w :: rest) ->
        walk_list (u :: w :: rest).

  (**
    [walk_to_list] converts a length-[k] walk into an explicit list of [S k] vertices.

    Takes [u] ([nat]) which is the starting vertex.
    Takes [v] ([nat]) which is the ending vertex.
    Takes [k] ([nat]) which is the walk length.
  *)
  Lemma walk_to_list :
    forall u v k,
      walk u v k ->
      exists rest,
        walk_list (u :: rest) /\
        length (u :: rest) = S k /\
        last (u :: rest) 0 = v.
  Proof.
    intros u v k Hw.
    induction Hw as [u Hu | u w v k Hu Hedge Hrest IH].
    - exists [].
      split; [apply wl_single; exact Hu | split; reflexivity].
    - destruct IH as [rest [Hwl [Hlength Hlast]]].
      exists (w :: rest).
      repeat split.
      + apply wl_cons; [exact Hu | exact Hedge | exact Hwl].
      + simpl in *.
        lia.
      + exact Hlast.
  Qed.

  (**
    [walk_list_subwalk] extracts a directed walk between any two positions in a valid
    vertex list.

    Takes [vs] ([list nat]) which is the vertex sequence.
    Takes [a] ([list nat]) which is the prefix before the subwalk.
    Takes [x] ([nat]) which is the subwalk start vertex.
    Takes [b] ([list nat]) which is the interior of the subwalk.
    Takes [y] ([nat]) which is the subwalk end vertex.
    Takes [c] ([list nat]) which is the suffix after the subwalk.
  *)
  Lemma walk_list_subwalk :
    forall vs a x b y c,
      walk_list vs ->
      vs = a ++ x :: b ++ y :: c ->
      walk x y (S (length b)).
  Proof.
    intros vs a x b y c Hwl.
    revert a x b y c.
    induction Hwl as [u Hu | u w rest Hu Hedge Hrest IH]; intros a x b y c Heq.
    - destruct a as [| a0 a1]; simpl in Heq.
      + inversion Heq.
        destruct b; discriminate.
      + inversion Heq.
        destruct a1; discriminate.
    - destruct a as [| a0 a1].
      + simpl in Heq.
        inversion Heq; subst x.
        destruct b as [| b0 b1].
        * simpl in H1.
          inversion H1; subst w.
          eapply walk_cons; [exact Hu | exact Hedge |].
          inversion Hrest; subst; apply walk_nil; assumption.
        * simpl in H1.
          inversion H1; subst w.
          eapply walk_cons; [exact Hu | exact Hedge |].
          apply (IH [] b0 b1 y c).
          exact H1.
      + simpl in Heq.
        inversion Heq; subst a0.
        exact (IH a1 x b y c H1).
  Qed.

  (**
    [walk_list_nodup_of_acyclic] shows that in an acyclic graph no walk can repeat a
    vertex.

    Takes [vs] ([list nat]) which is the vertex sequence.
  *)
  Lemma walk_list_nodup_of_acyclic :
    acyclic ->
    forall vs,
      walk_list vs ->
      NoDup vs.
  Proof.
    intros Hacyclic vs Hwl.
    induction Hwl as [u Hu | u w rest Hu Hedge Hrest IH].
    - constructor; [intros Hin; inversion Hin | constructor].
    - constructor; [| exact IH].
      intros Hin.
      apply in_split in Hin.
      destruct Hin as [b [c Heq]].
      assert (Hfull : u :: w :: rest = [] ++ u :: b ++ u :: c) by
        (simpl; rewrite Heq; reflexivity).
      pose proof (walk_list_subwalk (u :: w :: rest) [] u b u c
        (wl_cons u w rest Hu Hedge Hrest) Hfull) as Hcyc.
      apply (Hacyclic u (S (length b))); [lia | exact Hcyc].
  Qed.

  (**
    [walk_list_all_lt] shows every vertex in a walk list is strictly below
    [vertex_count].

    Takes [vs] ([list nat]) which is the vertex sequence.
  *)
  Lemma walk_list_all_lt :
    forall vs,
      walk_list vs ->
      forall v, In v vs -> v < vertex_count.
  Proof.
    intros vs Hwl.
    induction Hwl as [u Hu | u w rest Hu _ Hrest IH]; intros v Hin.
    - destruct Hin as [-> | []].
      exact Hu.
    - destruct Hin as [-> | Hin].
      + exact Hu.
      + exact (IH v Hin).
  Qed.

  (**
    [nodup_lt_length_le] bounds the length of any duplicate-free list of natural numbers
    strictly below [bound].

    Takes [bound] ([nat]) which is the strict upper bound on elements.
    Takes [xs] ([list nat]) which is a duplicate-free list below [bound].
  *)
  Lemma nodup_lt_length_le :
    forall bound xs,
      NoDup xs ->
      (forall x, In x xs -> x < bound) ->
      length xs <= bound.
  Proof.
    intros bound xs Hnodup Hlt.
    rewrite <- (length_seq bound 0).
    apply NoDup_incl_length; [exact Hnodup |].
    intros x Hin.
    apply in_seq.
    pose proof (Hlt x Hin).
    lia.
  Qed.

  (**
    [acyclic_walk_length_lt_N] bounds every walk in an acyclic [vertex_count]-vertex
    graph to strictly fewer than [vertex_count] edges.

    Takes [u] ([nat]) which is the start vertex.
    Takes [v] ([nat]) which is the end vertex.
    Takes [k] ([nat]) which is the walk length.
  *)
  Theorem acyclic_walk_length_lt_N :
    acyclic ->
    forall u v k,
      walk u v k ->
      k < vertex_count.
  Proof.
    intros Hacyclic u v k Hw.
    destruct (walk_to_list u v k Hw) as [rest [Hwl [Hlength _]]].
    pose proof (walk_list_nodup_of_acyclic Hacyclic (u :: rest) Hwl) as Hnodup.
    pose proof (walk_list_all_lt (u :: rest) Hwl) as Hlt.
    pose proof (nodup_lt_length_le vertex_count (u :: rest) Hnodup Hlt) as Hle.
    lia.
  Qed.

End GraphBasics.

Section KahnTopologicalSort.

  (**
    [vertex_count] is the number of vertices in the directed graph, indexed from [0] to
    [vertex_count - 1].
  *)
  Variable vertex_count : nat.

  (**
    [adjacency] maps each vertex index to its list of outgoing neighbour indices.
  *)
  Variable adjacency : nat -> list nat.

  (**
    [count_occ_nat] counts occurrences of [x] in [xs].

    Takes [x] ([nat]) which is the target value.
    Takes [xs] ([list nat]) which is the list to scan.
  *)
  Definition count_occ_nat (x : nat) (xs : list nat) : nat :=
    count_occ Nat.eq_dec xs x.

  (**
    [in_degree_from] counts incoming edges into [v] from vertices in [sources].

    Takes [sources] ([list nat]) which lists the active source vertices.
    Takes [v] ([nat]) which is the target vertex.
  *)
  Fixpoint in_degree_from (sources : list nat) (v : nat) : nat :=
    match sources with
    | []        => 0
    | u :: rest => count_occ_nat v (adjacency u) + in_degree_from rest v
    end.

  (**
    [in_degree] counts all incoming edges into [v] across [0 .. vertex_count - 1].

    Takes [v] ([nat]) which is the target vertex.
  *)
  Definition in_degree (v : nat) : nat :=
    in_degree_from (seq 0 vertex_count) v.

  (**
    [in_degree_from_zero_iff] characterises zero incoming degree as absence of incoming
    edges from every vertex in [sources].

    Takes [sources] ([list nat]) which lists the source vertices.
    Takes [v] ([nat]) which is the target vertex.
  *)
  Lemma in_degree_from_zero_iff :
    forall sources v,
      in_degree_from sources v = 0 <->
      forall u, In u sources -> ~ edge adjacency u v.
  Proof.
    induction sources as [| u rest IH]; intros v; simpl.
    - split; [intros _ x Hin; inversion Hin | intros _; reflexivity].
    - split.
      + intros Hz x [-> | Hin].
        * assert (Hc : count_occ_nat v (adjacency x) = 0) by lia.
          unfold count_occ_nat in Hc.
          apply (proj2 (count_occ_not_In Nat.eq_dec (adjacency x) v) Hc).
        * apply (proj1 (IH v) ltac:(lia) x Hin).
      + intros Hall.
        assert (Hu : ~ edge adjacency u v) by (apply Hall; left; reflexivity).
        assert (Hc : count_occ_nat v (adjacency u) = 0).
        { unfold count_occ_nat.
          apply (proj1 (count_occ_not_In Nat.eq_dec (adjacency u) v)).
          exact Hu. }
        assert (Hr : in_degree_from rest v = 0).
        { apply (proj2 (IH v)).
          intros x Hin.
          apply Hall.
          right.
          exact Hin. }
        lia.
  Qed.

  (**
    [in_degree_from_app] splits incoming degree additively across appended source lists.

    Takes [xs] ([list nat]) which is the first source list.
    Takes [ys] ([list nat]) which is the second source list.
    Takes [v] ([nat]) which is the target vertex.
  *)
  Lemma in_degree_from_app :
    forall xs ys v,
      in_degree_from (xs ++ ys) v = in_degree_from xs v + in_degree_from ys v.
  Proof.
    induction xs as [| x xs IH]; intros ys v; simpl; [reflexivity |].
    rewrite IH.
    lia.
  Qed.

  (**
    [in_degree_from_remove] decrements incoming degree by the multiplicity of edges from
    a removed vertex.

    Takes [sources] ([list nat]) which is a duplicate-free list containing [u].
    Takes [u] ([nat]) which is the vertex removed from [sources].
    Takes [v] ([nat]) which is the target vertex.
  *)
  Lemma in_degree_from_remove :
    forall sources u v,
      NoDup sources ->
      In u sources ->
      in_degree_from sources v =
      count_occ_nat v (adjacency u) + in_degree_from (remove Nat.eq_dec u sources) v.
  Proof.
    induction sources as [| x xs IH]; intros u v Hnodup Hin; [inversion Hin |].
    inversion Hnodup as [| ? ? HnotIn Hndxs]; subst.
    simpl.
    destruct (Nat.eq_dec u x) as [-> | Hneq].
    - rewrite (notin_remove Nat.eq_dec xs x HnotIn).
      reflexivity.
    - destruct Hin as [Heq | Hinxs]; [congruence |].
      simpl.
      rewrite (IH u v Hndxs Hinxs).
      lia.
  Qed.

  (**
    [kahn_valid_order] captures the prefix invariant of Kahn's topological sort: [order]
    is a duplicate-free list of vertices below [vertex_count] such that every vertex in
    [order] has all its predecessors from [0..vertex_count-1] strictly earlier in
    [order].

    Takes [order] ([list nat]) which is the emitted vertex sequence.
  *)
  Inductive kahn_valid_order : list nat -> Prop :=
    (**
      [kahn_nil] accepts the empty topological prefix.
    *)
    | kahn_nil :
        kahn_valid_order []

    (**
      [kahn_snoc] appends a fresh in-bounds vertex whose predecessors all appear in
      [prefix].
    *)
    | kahn_snoc : forall prefix v,
        kahn_valid_order prefix ->
        v < vertex_count ->
        ~ In v prefix ->
        (forall u, u < vertex_count -> edge adjacency u v -> In u prefix) ->
        kahn_valid_order (prefix ++ [v]).

  (**
    [kahn_valid_order_nodup] proves every Kahn prefix is duplicate-free.

    Takes [order] ([list nat]) which is a valid Kahn order.
  *)
  Lemma kahn_valid_order_nodup :
    forall order,
      kahn_valid_order order ->
      NoDup order.
  Proof.
    intros order Hk.
    induction Hk as [| prefix v Hk IH Hv Hnot_in Hpred].
    - constructor.
    - apply NoDup_app; [exact IH | constructor; [intros Hin; inversion Hin | constructor] |].
      intros x Hinx [-> | []].
      exact (Hnot_in Hinx).
  Qed.

  (**
    [kahn_valid_order_lt] proves every vertex in a Kahn prefix is below [vertex_count].

    Takes [order] ([list nat]) which is a valid Kahn order.
  *)
  Lemma kahn_valid_order_lt :
    forall order,
      kahn_valid_order order ->
      forall v, In v order -> v < vertex_count.
  Proof.
    intros order Hk.
    induction Hk as [| prefix v Hk IH Hv Hnot_in Hpred]; intros x Hin.
    - inversion Hin.
    - apply in_app_or in Hin.
      destruct Hin as [Hin | [-> | []]]; [exact (IH x Hin) | exact Hv].
  Qed.

  (**
    [index_of] finds the zero-based position of [v] in [xs].

    Takes [v] ([nat]) which is the vertex to locate.
    Takes [xs] ([list nat]) which is the list to search.
  *)
  Fixpoint index_of (v : nat) (xs : list nat) : nat :=
    match xs with
    | []        => 0
    | x :: rest => if Nat.eq_dec v x then 0 else S (index_of v rest)
    end.

  (**
    [index_of_lt_length] shows that [index_of v xs < length xs] whenever [In v xs].

    Takes [v] ([nat]) which is the searched vertex.
    Takes [xs] ([list nat]) which contains [v].
  *)
  Lemma index_of_lt_length :
    forall v xs,
      In v xs ->
      index_of v xs < length xs.
  Proof.
    intros v xs Hin.
    induction xs as [| x rest IH]; [inversion Hin |].
    simpl.
    destruct (Nat.eq_dec v x) as [-> | Hneq]; [lia |].
    destruct Hin as [-> | Hin]; [congruence |].
    specialize (IH Hin).
    lia.
  Qed.

  (**
    [index_of_app_l] preserves position when appending to the right.

    Takes [v] ([nat]) which is in [xs].
    Takes [xs] ([list nat]) which is the prefix.
    Takes [ys] ([list nat]) which is the suffix.
  *)
  Lemma index_of_app_l :
    forall v xs ys,
      In v xs ->
      index_of v (xs ++ ys) = index_of v xs.
  Proof.
    intros v xs ys Hin.
    induction xs as [| x rest IH]; [inversion Hin |].
    simpl.
    destruct (Nat.eq_dec v x) as [-> | Hneq]; [reflexivity |].
    destruct Hin as [-> | Hin]; [congruence |].
    f_equal.
    exact (IH Hin).
  Qed.

  (**
    [index_of_app_r_single] places a fresh appended vertex at [length xs].

    Takes [v] ([nat]) which is not in [xs].
    Takes [xs] ([list nat]) which is the prefix.
  *)
  Lemma index_of_app_r_single :
    forall v xs,
      ~ In v xs ->
      index_of v (xs ++ [v]) = length xs.
  Proof.
    intros v xs Hnot_in.
    induction xs as [| x rest IH].
    - simpl.
      destruct (Nat.eq_dec v v); [reflexivity | congruence].
    - simpl.
      destruct (Nat.eq_dec v x) as [-> | Hneq].
      + exfalso.
        apply Hnot_in.
        left.
        reflexivity.
      + f_equal.
        apply IH.
        intros Hin.
        apply Hnot_in.
        right.
        exact Hin.
  Qed.

  (**
    [nth_index_of] proves [nth (index_of v xs) xs 0 = v] when [In v xs].

    Takes [v] ([nat]) which is in [xs].
    Takes [xs] ([list nat]) which contains [v].
  *)
  Lemma nth_index_of :
    forall v xs,
      In v xs ->
      nth (index_of v xs) xs 0 = v.
  Proof.
    intros v xs Hin.
    induction xs as [| x rest IH]; [inversion Hin |].
    simpl.
    destruct (Nat.eq_dec v x) as [-> | Hneq]; [reflexivity |].
    destruct Hin as [-> | Hin]; [congruence |].
    exact (IH Hin).
  Qed.

  (**
    [index_of_nth] proves [index_of (nth i xs 0) xs = i] on duplicate-free lists,
    completing the bijection between positions and vertices.

    Takes [xs] ([list nat]) which is duplicate-free.
    Takes [i] ([nat]) which is a valid position in [xs].
  *)
  Lemma index_of_nth :
    forall xs i,
      NoDup xs ->
      i < length xs ->
      index_of (nth i xs 0) xs = i.
  Proof.
    induction xs as [| x rest IH]; intros i Hnodup Hi; [simpl in Hi; lia |].
    inversion Hnodup as [| ? ? Hnot_in Hndrest]; subst.
    destruct i as [| i']; simpl.
    - destruct (Nat.eq_dec x x); [reflexivity | congruence].
    - destruct (Nat.eq_dec (nth i' rest 0) x) as [Heq | Hneq].
      + exfalso.
        apply Hnot_in.
        rewrite <- Heq.
        apply nth_In.
        simpl in Hi.
        lia.
      + f_equal.
        apply IH; [exact Hndrest | simpl in Hi; lia].
  Qed.

  (**
    [kahn_valid_order_edge_lt] shows every edge targeting a vertex in [order] goes from
    a strictly smaller index to a larger index.

    Takes [order] ([list nat]) which is a valid Kahn order.
  *)
  Lemma kahn_valid_order_edge_lt :
    forall order,
      kahn_valid_order order ->
      forall u v,
        u < vertex_count ->
        In v order ->
        edge adjacency u v ->
        In u order /\ index_of u order < index_of v order.
  Proof.
    intros order Hk.
    induction Hk as [| prefix w Hk IH Hw Hnot_in Hpred]; intros u v Hu Hinv Hedge.
    - inversion Hinv.
    - apply in_app_or in Hinv.
      destruct Hinv as [Hinv | [-> | []]].
      + destruct (IH u v Hu Hinv Hedge) as [Hinu Hlt].
        split.
        * apply in_or_app.
          left.
          exact Hinu.
        * rewrite index_of_app_l by exact Hinu.
          rewrite index_of_app_l by exact Hinv.
          exact Hlt.
      + pose proof (Hpred u Hu Hedge) as Hinu.
        split.
        * apply in_or_app.
          left.
          exact Hinu.
        * rewrite index_of_app_l by exact Hinu.
          rewrite index_of_app_r_single by exact Hnot_in.
          apply index_of_lt_length.
          exact Hinu.
  Qed.

  (**
    [nodup_lt_full_in] shows that a duplicate-free list of length [vertex_count] with
    all elements below [vertex_count] contains every vertex [v < vertex_count].

    Takes [xs] ([list nat]) which has length [vertex_count] and elements below
    [vertex_count].
  *)
  Lemma nodup_lt_full_in :
    forall xs,
      NoDup xs ->
      (forall x, In x xs -> x < vertex_count) ->
      length xs = vertex_count ->
      forall v, v < vertex_count -> In v xs.
  Proof.
    intros xs Hnodup Hlt Hlength v Hv.
    destruct (in_dec Nat.eq_dec v xs) as [Hin | Hnot_in]; [exact Hin |].
    exfalso.
    assert (Hnodup' : NoDup (v :: xs)) by (constructor; [exact Hnot_in | exact Hnodup]).
    assert (Hlt' : forall x, In x (v :: xs) -> x < vertex_count).
    { intros x [-> | Hin]; [exact Hv | exact (Hlt x Hin)]. }
    pose proof (nodup_lt_length_le vertex_count (v :: xs) Hnodup' Hlt') as Hle.
    simpl in Hle.
    lia.
  Qed.

  (**
    [kahn_full_bijection_and_topo] proves that on a closed graph, when Kahn's sort
    visits all [vertex_count] vertices, [order] is a bijection on [0 .. vertex_count -
    1] and a strict topological order, hence the graph is acyclic.

    Takes [order] ([list nat]) which is a valid Kahn order of length [vertex_count].
  *)
  Theorem kahn_full_bijection_and_topo :
    graph_closed vertex_count adjacency ->
    forall order,
      kahn_valid_order order ->
      length order = vertex_count ->
      (forall v, v < vertex_count ->
        In v order /\ index_of v order < vertex_count /\ nth (index_of v order) order 0 = v) /\
      (forall i, i < vertex_count ->
        nth i order 0 < vertex_count /\ index_of (nth i order 0) order = i) /\
      strict_topo_order vertex_count adjacency (fun v => index_of v order) /\
      acyclic vertex_count adjacency.
  Proof.
    intros Hclosed order Hk Hlength.
    pose proof (kahn_valid_order_nodup order Hk) as Hnodup.
    pose proof (kahn_valid_order_lt order Hk) as Hlt.
    assert (Hfull : forall v, v < vertex_count -> In v order).
    { apply nodup_lt_full_in; assumption. }
    assert (Htopo : strict_topo_order vertex_count adjacency (fun v => index_of v order)).
    { intros u v Hu Hedge.
      pose proof (Hclosed u v Hu Hedge) as Hv.
      pose proof (Hfull v Hv) as Hinv.
      destruct (kahn_valid_order_edge_lt order Hk u v Hu Hinv Hedge) as [_ Hidx].
      exact Hidx. }
    split; [| split; [| split]].
    - intros x Hx.
      pose proof (Hfull x Hx) as Hinx.
      split; [exact Hinx |].
      split.
      + rewrite <- Hlength.
        apply index_of_lt_length.
        exact Hinx.
      + apply nth_index_of.
        exact Hinx.
    - intros i Hi.
      split.
      + apply Hlt.
        apply nth_In.
        lia.
      + apply index_of_nth; [exact Hnodup | lia].
    - exact Htopo.
    - apply (strict_topo_order_acyclic vertex_count adjacency (fun v => index_of v order)).
      exact Htopo.
  Qed.

  (**
    [acyclic_exists_unvisited_source] shows that in an acyclic graph, any proper Kahn
    prefix has an unvisited vertex whose incoming edges all come from the prefix.

    Takes [prefix] ([list nat]) which is a Kahn prefix with length below [vertex_count].
  *)
  Lemma acyclic_exists_unvisited_source :
    acyclic vertex_count adjacency ->
    forall prefix,
      kahn_valid_order prefix ->
      length prefix < vertex_count ->
      exists v,
        v < vertex_count /\
        ~ In v prefix /\
        (forall u, u < vertex_count -> edge adjacency u v -> In u prefix).
  Proof.
    intros Hacyclic prefix Hk Hlength.
    assert (Hexists_unvis : exists w, w < vertex_count /\ ~ In w prefix).
    { assert (Hex : exists w, In w (seq 0 vertex_count) /\ ~ In w prefix).
      { destruct (List.Exists_dec (fun w => ~ In w prefix) (seq 0 vertex_count)
          (fun w => match in_dec Nat.eq_dec w prefix with
                    | left h => right (fun f => f h)
                    | right h => left h
                    end)) as [Hex | Hall].
        - apply Exists_exists in Hex.
          exact Hex.
        - exfalso.
          assert (Hincl : incl (seq 0 vertex_count) prefix).
          { intros x Hx.
            destruct (in_dec Nat.eq_dec x prefix) as [Hin | Hnot_in]; [exact Hin |].
            exfalso.
            apply Hall.
            apply Exists_exists.
            exists x.
            split; [exact Hx | exact Hnot_in]. }
          pose proof (NoDup_incl_length (seq_NoDup vertex_count 0) Hincl) as Hle.
          rewrite length_seq in Hle.
          lia. }
      destruct Hex as [w [Hin Hnot_in]].
      apply in_seq in Hin.
      exists w.
      split; [lia | exact Hnot_in]. }
    assert (Hwalk_up :
      forall m,
        (forall v, v < vertex_count -> ~ In v prefix ->
          exists u, u < vertex_count /\ ~ In u prefix /\ edge adjacency u v) ->
        exists u v, walk vertex_count adjacency u v m /\ ~ In u prefix).
    { induction m as [| m IH]; intros Hstep.
      - destruct Hexists_unvis as [w [Hw Hnot_in]].
        exists w, w.
        split; [apply walk_nil; exact Hw | exact Hnot_in].
      - destruct (IH Hstep) as [u [v [Hw Hnot_in]]].
        pose proof (walk_vertices_lt vertex_count adjacency u v m Hw) as [Hu _].
        destruct (Hstep u Hu Hnot_in) as [p [Hp [Hpnin Hedge]]].
        exists p, v.
        split; [eapply walk_cons; [exact Hp | exact Hedge | exact Hw] | exact Hpnin]. }
    destruct (List.Exists_dec
      (fun v => ~ In v prefix /\
        forall u, u < vertex_count -> edge adjacency u v -> In u prefix)
      (seq 0 vertex_count)) as [Hex | Hnone].
    - intros v.
      destruct (in_dec Nat.eq_dec v prefix) as [Hinv | Hninv].
      + right.
        intros [H _].
        exact (H Hinv).
      + destruct (List.Exists_dec
          (fun u => edge adjacency u v /\ ~ In u prefix)
          (seq 0 vertex_count)) as [Hbad | Hgood].
        * intros u.
          destruct (in_dec Nat.eq_dec v (adjacency u)) as [He | Hne];
            destruct (in_dec Nat.eq_dec u prefix) as [Hiu | Hniu];
            try (left; split; assumption);
            right; intros [? ?]; contradiction.
        * right.
          intros [_ Hall].
          apply Exists_exists in Hbad.
          destruct Hbad as [u [Huseq [Hedge Hniu]]].
          apply in_seq in Huseq.
          exact (Hniu (Hall u ltac:(lia) Hedge)).
        * left.
          split; [exact Hninv |].
          intros u Hu Hedge.
          destruct (in_dec Nat.eq_dec u prefix) as [Hiu | Hniu]; [exact Hiu |].
          exfalso.
          apply Hgood.
          apply Exists_exists.
          exists u.
          split; [apply in_seq; lia | split; assumption].
    - apply Exists_exists in Hex.
      destruct Hex as [v [Hvseq [Hnot_in Hall]]].
      apply in_seq in Hvseq.
      exists v.
      repeat split; [lia | exact Hnot_in | exact Hall].
    - exfalso.
      assert (Hstep :
        forall v, v < vertex_count -> ~ In v prefix ->
        exists u, u < vertex_count /\ ~ In u prefix /\ edge adjacency u v).
      { intros v Hv Hnot_in.
        destruct (List.Exists_dec
          (fun u => ~ In u prefix /\ edge adjacency u v)
          (seq 0 vertex_count)) as [Hfound | Hno].
        - intros u.
          destruct (in_dec Nat.eq_dec u prefix) as [Hiu | Hniu];
            destruct (in_dec Nat.eq_dec v (adjacency u)) as [He | Hne];
            try (left; split; assumption);
            right; intros [? ?]; contradiction.
        - apply Exists_exists in Hfound.
          destruct Hfound as [u [Huseq [Hniu Hedge]]].
          apply in_seq in Huseq.
          exists u.
          repeat split; [lia | exact Hniu | exact Hedge].
        - exfalso.
          apply Hnone.
          apply Exists_exists.
          exists v.
          split; [apply in_seq; lia |].
          split; [exact Hnot_in |].
          intros u Hu Hedge.
          destruct (in_dec Nat.eq_dec u prefix) as [Hiu | Hniu]; [exact Hiu |].
          exfalso.
          apply Hno.
          apply Exists_exists.
          exists u.
          split; [apply in_seq; lia | split; assumption]. }
      destruct (Hwalk_up vertex_count Hstep) as [u [v [Hw _]]].
      pose proof
        (acyclic_walk_length_lt_N vertex_count adjacency Hacyclic u v vertex_count Hw)
        as Hwalk_lt_count.
      lia.
  Qed.

  (**
    [kahn_complete] proves that every acyclic graph admits a complete Kahn topological
    order visiting all [vertex_count] vertices.
  *)
  Theorem kahn_complete :
    acyclic vertex_count adjacency ->
    exists order,
      kahn_valid_order order /\
      length order = vertex_count.
  Proof.
    intros Hacyclic.
    assert (Hbuild :
      forall k,
        k <= vertex_count ->
        exists order, kahn_valid_order order /\ length order = k).
    { induction k as [| k IH]; intros Hk.
      - exists [].
        split; [apply kahn_nil | reflexivity].
      - destruct (IH ltac:(lia)) as [prefix [Hpref Hlength]].
        destruct (acyclic_exists_unvisited_source Hacyclic prefix Hpref ltac:(lia))
          as [v [Hv [Hnot_in Hpred]]].
        exists (prefix ++ [v]).
        split.
        + apply kahn_snoc; assumption.
        + rewrite length_app, Hlength.
          simpl.
          lia. }
    exact (Hbuild vertex_count (Nat.le_refl vertex_count)).
  Qed.

  (**
    [kahn_complete_iff_acyclic] states the soundness and completeness equivalence: a
    closed [vertex_count]-vertex graph is acyclic if and only if Kahn's algorithm
    produces a valid topological order visiting all [vertex_count] vertices.
  *)
  Theorem kahn_complete_iff_acyclic :
    graph_closed vertex_count adjacency ->
    (exists order, kahn_valid_order order /\ length order = vertex_count) <->
    acyclic vertex_count adjacency.
  Proof.
    intros Hclosed.
    split.
    - intros [order [Hk Hlength]].
      destruct (kahn_full_bijection_and_topo Hclosed order Hk Hlength) as [_ [_ [_ Hacyclic]]].
      exact Hacyclic.
    - apply kahn_complete.
  Qed.

  (**
    [kahn_maximal_stuck_implies_cycle] proves that if a Kahn run terminates with no
    remaining zero-indegree unvisited vertex and fewer than [vertex_count] vertices
    ordered, the graph contains a directed cycle.

    Takes [order] ([list nat]) which is the maximal Kahn output.
  *)
  Theorem kahn_maximal_stuck_implies_cycle :
    forall order,
      kahn_valid_order order ->
      length order < vertex_count ->
      (forall v, v < vertex_count -> ~ In v order ->
        exists u, u < vertex_count /\ ~ In u order /\ edge adjacency u v) ->
      ~ acyclic vertex_count adjacency.
  Proof.
    intros order Hk Hlength Hstuck Hacyclic.
    destruct (acyclic_exists_unvisited_source Hacyclic order Hk Hlength)
      as [v [Hv [Hnot_in Hpred]]].
    destruct (Hstuck v Hv Hnot_in) as [u [Hu [Hniu Hedge]]].
    exact (Hniu (Hpred u Hu Hedge)).
  Qed.

End KahnTopologicalSort.

Section DAGDepthAndPathsDP.

  (**
    [vertex_count] is the number of vertices in the directed graph, indexed from [0] to
    [vertex_count - 1].
  *)
  Variable vertex_count : nat.

  (**
    [adjacency] maps each vertex index to its list of outgoing neighbour indices.
  *)
  Variable adjacency : nat -> list nat.

  (**
    [list_max_nat] returns the maximum element of [xs], or [0] when empty.

    Takes [xs] ([list nat]) which is a list of child depths.
  *)
  Fixpoint list_max_nat (xs : list nat) : nat :=
    match xs with
    | []        => 0
    | x :: rest => Nat.max x (list_max_nat rest)
    end.

  (**
    [list_sum_nat] returns the sum of elements of [xs].

    Takes [xs] ([list nat]) which is a list of child path counts.
  *)
  Fixpoint list_sum_nat (xs : list nat) : nat :=
    match xs with
    | []        => 0
    | x :: rest => x + list_sum_nat rest
    end.

  (**
    [list_max_nat_ge] shows every element of [xs] is bounded by [list_max_nat xs].

    Takes [xs] ([list nat]) which is the list of values.
    Takes [x] ([nat]) which is an element of [xs].
  *)
  Lemma list_max_nat_ge :
    forall xs x,
      In x xs ->
      x <= list_max_nat xs.
  Proof.
    induction xs as [| y rest IH]; intros x Hin; [inversion Hin |].
    simpl.
    destruct Hin as [-> | Hin]; [lia |].
    specialize (IH x Hin).
    lia.
  Qed.

  (**
    [list_max_nat_achieved] shows that a positive maximum is attained by some element of
    [xs].

    Takes [xs] ([list nat]) which is the list of values.
  *)
  Lemma list_max_nat_achieved :
    forall xs,
      list_max_nat xs = 0 \/
      exists x, In x xs /\ list_max_nat xs = x.
  Proof.
    induction xs as [| y rest IH].
    - left.
      reflexivity.
    - simpl.
      destruct IH as [Hz | [x [Hinx Hmax]]].
      + destruct y as [| y']; [left; lia |].
        right.
        exists (S y').
        split; [left; reflexivity | lia].
      + destruct (le_lt_dec y (list_max_nat rest)).
        * right.
          exists x.
          split; [right; exact Hinx | lia].
        * right.
          exists y.
          split; [left; reflexivity | lia].
  Qed.

  (**
    [dag_depth_dp] states the exact reverse-topological depth DP equation verified
    by [accumulateDAGNode] in [wire/dag_verify.go].

    Takes [depth] ([nat -> nat]) which maps each vertex to its subtree height.
  *)
  Definition dag_depth_dp (depth : nat -> nat) : Prop :=
    forall u, u < vertex_count ->
      depth u = S (list_max_nat (map depth (adjacency u))).

  (**
    [dag_paths_dp] states the exact reverse-topological expanded-path DP equation
    verified by [accumulateDAGNode] in [wire/dag_verify.go].

    Takes [paths] ([nat -> nat]) which maps each vertex to its expanded path count.
  *)
  Definition dag_paths_dp (paths : nat -> nat) : Prop :=
    forall u, u < vertex_count ->
      paths u = 1 + list_sum_nat (map paths (adjacency u)).

  (**
    [dag_depth_dp_ge_1] proves every vertex depth is at least 1.

    Takes [depth] ([nat -> nat]) which satisfies [dag_depth_dp].
    Takes [u] ([nat]) which is a vertex below [vertex_count].
  *)
  Lemma dag_depth_dp_ge_1 :
    forall depth u,
      dag_depth_dp depth ->
      u < vertex_count ->
      1 <= depth u.
  Proof.
    intros depth u Hdp Hu.
    rewrite (Hdp u Hu).
    lia.
  Qed.

  (**
    [dag_depth_dp_edge_lt] proves every outgoing edge strictly decreases depth.

    Takes [depth] ([nat -> nat]) which satisfies [dag_depth_dp].
    Takes [u] ([nat]) which is the source vertex.
    Takes [v] ([nat]) which is the target vertex.
  *)
  Lemma dag_depth_dp_edge_lt :
    forall depth u v,
      dag_depth_dp depth ->
      u < vertex_count ->
      edge adjacency u v ->
      depth v < depth u.
  Proof.
    intros depth u v Hdp Hu Hedge.
    rewrite (Hdp u Hu).
    assert (Hin : In (depth v) (map depth (adjacency u))).
    { apply in_map.
      exact Hedge. }
    pose proof (list_max_nat_ge (map depth (adjacency u)) (depth v) Hin) as Hge.
    lia.
  Qed.

  (**
    [dag_depth_dp_bounds_walk] proves that [depth u] upper-bounds the node count [S k]
    of every directed walk starting at [u].

    Takes [depth] ([nat -> nat]) which satisfies [dag_depth_dp].
    Takes [u] ([nat]) which is the start vertex.
    Takes [v] ([nat]) which is the end vertex.
    Takes [k] ([nat]) which is the walk edge count.
  *)
  Theorem dag_depth_dp_bounds_walk :
    forall depth u v k,
      dag_depth_dp depth ->
      walk vertex_count adjacency u v k ->
      S k <= depth u.
  Proof.
    intros depth u v k Hdp Hw.
    induction Hw as [u Hu | u w v k Hu Hedge Hrest IH].
    - apply dag_depth_dp_ge_1; assumption.
    - pose proof (dag_depth_dp_edge_lt depth u w Hdp Hu Hedge) as Hlt.
      lia.
  Qed.

  (**
    [dag_depth_dp_achieved] proves that on a closed graph, [depth u] is attained by an
    actual directed walk of [depth u - 1] edges from [u].

    Takes [depth] ([nat -> nat]) which satisfies [dag_depth_dp].
    Takes [u] ([nat]) which is the start vertex.
  *)
  Theorem dag_depth_dp_achieved :
    graph_closed vertex_count adjacency ->
    forall depth,
      dag_depth_dp depth ->
      forall d u,
        u < vertex_count ->
        depth u = S d ->
        exists v, walk vertex_count adjacency u v d.
  Proof.
    intros Hclosed depth Hdp.
    induction d as [| d IH]; intros u Hu Hdu.
    - exists u.
      apply walk_nil.
      exact Hu.
    - rewrite (Hdp u Hu) in Hdu.
      assert (Hmax : list_max_nat (map depth (adjacency u)) = S d) by lia.
      destruct (list_max_nat_achieved (map depth (adjacency u))) as [Hz | [y [Hiny Hy]]].
      + lia.
      + apply in_map_iff in Hiny.
        destruct Hiny as [w [Hdw HwIn]].
        pose proof (Hclosed u w Hu HwIn) as HwN.
        destruct (IH w HwN ltac:(lia)) as [v Hw].
        exists v.
        eapply walk_cons; [exact Hu | exact HwIn | exact Hw].
  Qed.

  (**
    [dag_depth_dp_le_N] proves that in a closed acyclic graph, [depth u <=
    vertex_count].

    Takes [depth] ([nat -> nat]) which satisfies [dag_depth_dp].
    Takes [u] ([nat]) which is a vertex below [vertex_count].
  *)
  Theorem dag_depth_dp_le_N :
    graph_closed vertex_count adjacency ->
    acyclic vertex_count adjacency ->
    forall depth u,
      dag_depth_dp depth ->
      u < vertex_count ->
      depth u <= vertex_count.
  Proof.
    intros Hclosed Hacyclic depth u Hdp Hu.
    pose proof (dag_depth_dp_ge_1 depth u Hdp Hu) as Hge1.
    destruct (depth u) as [| d] eqn:Hdu; [lia |].
    destruct (dag_depth_dp_achieved Hclosed depth Hdp d u Hu Hdu) as [v Hw].
    pose proof (acyclic_walk_length_lt_N vertex_count adjacency Hacyclic u v d Hw) as Hlt.
    lia.
  Qed.

  (**
    [walks_from] enumerates all directed walks (as vertex lists) starting at [source]
    with [fuel] bounding the maximum edge count.

    Takes [fuel] ([nat]) which caps the walk length.
    Takes [source] ([nat]) which is the starting vertex.
  *)
  Fixpoint walks_from (fuel source : nat) : list (list nat) :=
    match fuel with
    | 0           => [[source]]
    | S remaining =>
        [source] ::
          flat_map (fun target => map (cons source) (walks_from remaining target))
            (adjacency source)
    end.

  (**
    [length_flat_map_sum] expresses the length of a [flat_map] as a sum of individual
    list lengths.

    Takes [f] ([nat -> list A]) which maps each element to a list.
    Takes [xs] ([list nat]) which is the input list.
  *)
  Lemma length_flat_map_sum :
    forall {A : Type} (f : nat -> list A) (xs : list nat),
      length (flat_map f xs) = list_sum_nat (map (fun x => length (f x)) xs).
  Proof.
    intros A f xs.
    induction xs as [| x rest IH]; simpl; [reflexivity |].
    rewrite length_app, IH.
    reflexivity.
  Qed.

  (**
    [dag_paths_dp_eq_walk_count] proves that when [fuel] reaches at least [depth u],
    [paths u] equals the exact number of directed walks starting at [u].

    Takes [depth] ([nat -> nat]) which satisfies [dag_depth_dp].
    Takes [paths] ([nat -> nat]) which satisfies [dag_paths_dp].
    Takes [fuel] ([nat]) which is at least [depth u].
    Takes [u] ([nat]) which is a vertex below [vertex_count].
  *)
  Theorem dag_paths_dp_eq_walk_count :
    graph_closed vertex_count adjacency ->
    forall depth paths,
      dag_depth_dp depth ->
      dag_paths_dp paths ->
      forall fuel u,
        u < vertex_count ->
        depth u <= fuel ->
        paths u = length (walks_from fuel u).
  Proof.
    intros Hclosed depth paths Hdepth Hpaths.
    induction fuel as [| fuel IH]; intros u Hu Hle.
    - pose proof (dag_depth_dp_ge_1 depth u Hdepth Hu) as Hge1.
      lia.
    - rewrite (Hpaths u Hu).
      simpl.
      rewrite length_flat_map_sum.
      f_equal.
      f_equal.
      apply map_ext_in.
      intros v Hvin.
      rewrite length_map.
      pose proof (Hclosed u v Hu Hvin) as HvN.
      pose proof (dag_depth_dp_edge_lt depth u v Hdepth Hu Hvin) as Hlt.
      apply IH; [exact HvN | lia].
  Qed.

  (**
    [dag_depth_uint16_non_truncating] proves the exact non-truncation lemma for
    [wire/dag_verify.go]'s 16-bit [Depth] array: whenever [max_depth <= 65535] (or
    [vertex_count <= 65535]), every accepted node has [max_child_depth + 1 <= 65535],
    so narrowing to [uint16] is exact.

    Takes [max_child_depth] ([Z]) which is the maximum child depth.
    Takes [max_depth] ([Z]) which is the configured depth limit.
  *)
  Theorem dag_depth_uint16_non_truncating :
    forall max_child_depth max_depth : Z,
      (0 <= max_child_depth)%Z ->
      (max_child_depth < max_depth)%Z ->
      (max_depth <= 65535)%Z ->
      (Z.min (max_child_depth + 1) 65535 = max_child_depth + 1)%Z /\
      (0 <= max_child_depth + 1 <= 65535)%Z.
  Proof.
    intros max_child_depth max_depth Hnonneg Hlt Hdepth_cap.
    split; lia.
  Qed.

  (**
    [dag_depth_uint16_by_node_count] proves the alternative non-truncation condition in
    [verifyDAGHeap]: when [nodeCount <= 65535], every DAG depth is at most [nodeCount <=
    65535], so [uint16] never truncates even when [maxDepth > 65535].

    Takes [depth] ([nat -> nat]) which satisfies [dag_depth_dp].
    Takes [u] ([nat]) which is a vertex below [vertex_count].
  *)
  Theorem dag_depth_uint16_by_node_count :
    graph_closed vertex_count adjacency ->
    acyclic vertex_count adjacency ->
    (Z.of_nat vertex_count <= 65535)%Z ->
    forall depth u,
      dag_depth_dp depth ->
      u < vertex_count ->
      (Z.min (Z.of_nat (depth u)) 65535 = Z.of_nat (depth u))%Z.
  Proof.
    intros Hclosed Hacyclic HN depth u Hdp Hu.
    pose proof (dag_depth_dp_le_N Hclosed Hacyclic depth u Hdp Hu) as Hle.
    lia.
  Qed.

  (**
    [dag_paths_accumulate_no_overflow] justifies the overflow-free path accumulation
    check in [applyDAGDepthAndPaths].

    Takes [sum_paths] ([Z]) which is the running sum before the child edge.
    Takes [child_paths] ([Z]) which is the child's expanded path count.
    Takes [max_paths] ([Z]) which is the configured expanded-path cap.
  *)
  Theorem dag_paths_accumulate_no_overflow :
    forall sum_paths child_paths max_paths : Z,
      (0 <= sum_paths <= max_paths)%Z ->
      (0 <= child_paths)%Z ->
      (child_paths <= max_paths - sum_paths)%Z ->
      (0 <= sum_paths + child_paths <= max_paths)%Z.
  Proof.
    intros sum_paths child_paths max_paths Hsum Hchild Hfit.
    lia.
  Qed.

End DAGDepthAndPathsDP.

Section BFSTreeVerification.

  (**
    [node_count] is the total number of anchor nodes in the tree section.
  *)
  Variable node_count : nat.

  (**
    [root_count] is the number of root nodes indexed in [0 .. root_count - 1].
  *)
  Variable root_count : nat.

  (**
    [claim_start] gives the inclusive start of the child interval claimed by node [i]
    during [VerifyTree]'s BFS walk.
  *)
  Variable claim_start : nat -> nat.

  (**
    [claim_end] gives the exclusive end of the child interval claimed by node [i]
    during [VerifyTree]'s BFS walk.
  *)
  Variable claim_end : nat -> nat.

  (**
    [bfs_child] holds when node [p] claims child [v].

    Takes [p] ([nat]) which is the parent anchor index.
    Takes [v] ([nat]) which is the child anchor index.
  *)
  Definition bfs_child (p v : nat) : Prop :=
    p < node_count /\ claim_start p <= v /\ v < claim_end p.

  (**
    [bfs_cursor_valid] states the monotonic disjointness invariant enforced by
    [VerifyTree]'s [internalCursor]: node [0] starts at [root_count] (or later in
    compatible mode), each node's interval is non-decreasing and strictly ahead of the
    node itself, and successive nodes start at or after the previous node's end.
  *)
  Definition bfs_cursor_valid : Prop :=
    root_count <= claim_start 0 /\
    (forall p, p < node_count -> claim_start p <= claim_end p) /\
    (forall p, p < node_count -> claim_start p < claim_end p -> p < claim_start p) /\
    (forall p, S p < node_count -> claim_end p <= claim_start (S p)) /\
    (forall p, p < node_count -> claim_end p <= node_count).

  (**
    [bfs_cursor_strict] strengthens [bfs_cursor_valid] with gapless canonical ownership
    ([claim_start 0 = root_count], [claim_start (S p) = claim_end p], and final
    cursor equals [node_count]).
  *)
  Definition bfs_cursor_strict : Prop :=
    bfs_cursor_valid /\
    claim_start 0 = root_count /\
    (forall p, S p < node_count -> claim_start (S p) = claim_end p) /\
    (node_count = 0 \/ claim_end (node_count - 1) = node_count).

  (**
    [bfs_intervals_ordered] shows that for [p1 < p2 < node_count], all children of [p1]
    precede all children of [p2].

    Takes [p1] ([nat]) which is the earlier parent index.
    Takes [p2] ([nat]) which is the later parent index.
  *)
  Lemma bfs_intervals_ordered :
    bfs_cursor_valid ->
    forall p1 p2,
      p1 < p2 ->
      p2 < node_count ->
      claim_end p1 <= claim_start p2.
  Proof.
    intros [_ [Hle [_ [Hstep _]]]] p1 p2 Hlt H2.
    induction Hlt as [| p2 Hlt IH].
    - apply Hstep.
      exact H2.
    - specialize (IH ltac:(lia)).
      pose proof (Hle p2 ltac:(lia)) as Hle2.
      pose proof (Hstep p2 H2) as Hstep2.
      lia.
  Qed.

  (**
    [bfs_indegree_le_1] proves that every node has at most one parent ([indegree <= 1])
    under the BFS cursor invariant.

    Takes [p1] ([nat]) which is the first candidate parent.
    Takes [p2] ([nat]) which is the second candidate parent.
    Takes [v] ([nat]) which is the claimed child.
  *)
  Theorem bfs_indegree_le_1 :
    bfs_cursor_valid ->
    forall p1 p2 v,
      bfs_child p1 v ->
      bfs_child p2 v ->
      p1 = p2.
  Proof.
    intros Hvalid p1 p2 v [Hp1 [Hs1 He1]] [Hp2 [Hs2 He2]].
    destruct (Nat.lt_trichotomy p1 p2) as [Hlt | [Heq | Hgt]].
    - pose proof (bfs_intervals_ordered Hvalid p1 p2 Hlt Hp2) as Hord.
      lia.
    - exact Heq.
    - pose proof (bfs_intervals_ordered Hvalid p2 p1 Hgt Hp1) as Hord.
      lia.
  Qed.

  (**
    [bfs_roots_have_indegree_0] proves no external root [< root_count] is claimed as
    a child by any node.

    Takes [p] ([nat]) which is any parent node.
    Takes [v] ([nat]) which is an external root below [root_count].
  *)
  Theorem bfs_roots_have_indegree_0 :
    bfs_cursor_valid ->
    forall p v,
      v < root_count ->
      ~ bfs_child p v.
  Proof.
    intros Hvalid p v Hv [Hp [Hs He]].
    pose proof Hvalid as [Hstart0 [Hle _]].
    destruct p as [| p'].
    - lia.
    - assert (Hord : claim_end 0 <= claim_start (S p')).
      { apply bfs_intervals_ordered; [exact Hvalid | lia | exact Hp]. }
      pose proof (Hle 0 ltac:(lia)).
      lia.
  Qed.

  (**
    [bfs_parent_lt_child] proves every BFS parent index is strictly smaller than its
    child index, guaranteeing acyclicity.

    Takes [p] ([nat]) which is the parent node.
    Takes [v] ([nat]) which is the child node.
  *)
  Theorem bfs_parent_lt_child :
    bfs_cursor_valid ->
    forall p v,
      bfs_child p v ->
      p < v.
  Proof.
    intros [_ [_ [Hlt _]]] p v [Hp [Hs He]].
    pose proof (Hlt p Hp ltac:(lia)).
    lia.
  Qed.

  (**
    [bfs_strict_every_internal_has_parent] proves that in strict mode ([internalCursor =
    node_count]), every non-root node [root_count <= v < node_count] has a unique parent
    [p < v].

    Takes [v] ([nat]) which is an internal node in [[root_count, node_count)].
  *)
  Theorem bfs_strict_every_internal_has_parent :
    bfs_cursor_strict ->
    forall v,
      root_count <= v ->
      v < node_count ->
      exists! p, bfs_child p v.
  Proof.
    intros Hstrict v Hge Hv.
    destruct Hstrict as [Hvalid [H0 [Hadj Hlast]]].
    assert (Hex :
      forall k,
        k < node_count ->
        v < claim_end k ->
        exists p, p <= k /\ bfs_child p v).
    { induction k as [| k IH]; intros Hk Hvk.
      - exists 0.
        split; [lia |].
        unfold bfs_child.
        lia.
      - destruct (lt_dec v (claim_end k)) as [Hlt | Hnlt].
        + destruct (IH ltac:(lia) Hlt) as [p [Hpk Hchild]].
          exists p.
          split; [lia | exact Hchild].
        + exists (S k).
          split; [lia |].
          unfold bfs_child.
          pose proof (Hadj k Hk) as Heq.
          lia. }
    destruct Hlast as [Hz | Hfin]; [lia |].
    destruct (Hex (node_count - 1) ltac:(lia) ltac:(lia)) as [p [_ Hchild]].
    exists p.
    split; [exact Hchild |].
    intros p' Hchild'.
    exact (bfs_indegree_le_1 Hvalid p p' v Hchild Hchild').
  Qed.

  (**
    [tree_depth] witnesses a directed path from a root below [root_count] to
    node [v] with node count [d].

    Takes [v] ([nat]) which is the destination node.
    Takes [d] ([nat]) which is the node depth (roots have depth 1).
  *)
  Inductive tree_depth : nat -> nat -> Prop :=
    (**
      [td_root] assigns depth 1 to every external root below both [root_count] and
      [node_count].
    *)
    | td_root : forall r,
        r < root_count ->
        r < node_count ->
        tree_depth r 1

    (**
      [td_child] increments depth by one across a [bfs_child] parent-child edge.
    *)
    | td_child : forall p v d,
        tree_depth p d ->
        bfs_child p v ->
        tree_depth v (S d).

  (**
    [bfs_owned_completeness] proves that under contiguous gapless cursor advancement,
    [final_cursor = node_count] if and only if every vertex below [node_count] is either
    an external root or claimed by a parent (zero orphans).

    Takes [final_cursor] ([nat]) which is the cursor after visiting all nodes.
  *)
  Theorem bfs_owned_completeness :
    bfs_cursor_valid ->
    claim_start 0 = root_count ->
    (forall p, S p < node_count -> claim_start (S p) = claim_end p) ->
    node_count > 0 ->
    (claim_end (node_count - 1) = node_count <->
      forall v, v < node_count -> v < root_count \/ exists p, bfs_child p v).
  Proof.
    intros Hvalid H0 Hadj Hpos.
    split.
    - intros Hfin v Hv.
      destruct (lt_dec v root_count) as [Hroot | Hnroot].
      + left.
        exact Hroot.
      + right.
        assert (Hstrict : bfs_cursor_strict).
        { split; [exact Hvalid |].
          split; [exact H0 |].
          split; [exact Hadj |].
          right.
          exact Hfin. }
        destruct (bfs_strict_every_internal_has_parent Hstrict v ltac:(lia) Hv)
          as [p [Hchild _]].
        exists p.
        exact Hchild.
    - intros Hcov.
      destruct Hvalid as [Hstart0 [Hle [Hlt [Hstep Hbound]]]].
      pose proof (Hbound (node_count - 1) ltac:(lia)) as Hle_tot.
      destruct (lt_dec (claim_end (node_count - 1)) node_count) as [Hgap | Hdone]; [| lia].
      exfalso.
      destruct (Hcov (claim_end (node_count - 1)) Hgap) as [Hroot | [p [Hp [Hs He]]]].
      + assert (Hmono0 : claim_start 0 <= claim_end (node_count - 1)).
        { destruct (Nat.eq_dec (node_count - 1) 0) as [Hz | Hnz].
          - rewrite Hz.
            apply Hle.
            lia.
          - pose proof (bfs_intervals_ordered
              (conj Hstart0 (conj Hle (conj Hlt (conj Hstep Hbound))))
              0 (node_count - 1) ltac:(lia) ltac:(lia)) as Hord.
            pose proof (Hle 0 ltac:(lia)).
            pose proof (Hle (node_count - 1) ltac:(lia)).
            lia. }
        lia.
      + destruct (Nat.eq_dec p (node_count - 1)) as [Heqp | Hneqp].
        * subst p.
          lia.
        * pose proof (bfs_intervals_ordered
            (conj Hstart0 (conj Hle (conj Hlt (conj Hstep Hbound))))
            p (node_count - 1) ltac:(lia) ltac:(lia)) as Hord.
          pose proof (Hle (node_count - 1) ltac:(lia)).
          lia.
  Qed.

  (**
    [tree_depth_unique] proves that under [bfs_cursor_valid], every node has at most one
    valid depth from an external root.

    Takes [v] ([nat]) which is a tree vertex.
    Takes [d1] ([nat]) which is the first witnessed depth.
    Takes [d2] ([nat]) which is the second witnessed depth.
  *)
  Theorem tree_depth_unique :
    bfs_cursor_valid ->
    forall v d1 d2,
      tree_depth v d1 ->
      tree_depth v d2 ->
      d1 = d2.
  Proof.
    intros Hvalid v d1 d2 H1.
    revert d2.
    induction H1 as [r Hr Hnode_bound | p v d1 H1 IH Hch1]; intros d2 H2.
    - inversion H2 as [? ? ? | p' ? d' _ Hch2]; subst.
      + reflexivity.
      + exfalso.
        exact (bfs_roots_have_indegree_0 Hvalid p' r Hr Hch2).
    - inversion H2 as [? Hr ? | p' ? d' H2' Hch2]; subst.
      + exfalso.
        exact (bfs_roots_have_indegree_0 Hvalid p v Hr Hch1).
      + pose proof (bfs_indegree_le_1 Hvalid p p' v Hch1 Hch2) as ->.
        f_equal.
        exact (IH d' H2').
  Qed.

  (**
    [bfs_single_root_connected_tree] proves that when [root_count = 1] and strict
    owned-completeness holds, every vertex [v < node_count] has a unique root-to-node
    depth from root [0].

    Takes [v] ([nat]) which is any vertex below [node_count].
  *)
  Theorem bfs_single_root_connected_tree :
    root_count = 1 ->
    bfs_cursor_strict ->
    forall v,
      v < node_count ->
      exists d, tree_depth v d /\ 1 <= d /\ d <= S v.
  Proof.
    intros Hone Hstrict.
    assert (Hstrong :
      forall m v,
        v <= m ->
        v < node_count ->
        exists d, tree_depth v d /\ 1 <= d /\ d <= S v).
    { induction m as [| m IH]; intros v Hvm Hv.
      - assert (Hv0 : v = 0) by lia.
        subst v.
        exists 1.
        repeat split; [apply td_root; lia | lia | lia].
      - destruct (Nat.eq_dec v 0) as [-> | Hnz].
        + exists 1.
          repeat split; [apply td_root; lia | lia | lia].
        + destruct (bfs_strict_every_internal_has_parent Hstrict v ltac:(lia) Hv)
            as [p [Hchild _]].
          destruct Hstrict as [Hvalid _].
          pose proof (bfs_parent_lt_child Hvalid p v Hchild) as Hpv.
          destruct (IH p ltac:(lia) ltac:(lia)) as [dp [Hdp [Hge1 Hle]]].
          exists (S dp).
          repeat split; [eapply td_child; [exact Hdp | exact Hchild] | lia | lia]. }
    intros v Hv.
    exact (Hstrong v v (Nat.le_refl v) Hv).
  Qed.

  (**
    [bfs_level_spec] models the level-boundary sweep of [verifyTreeNodes] and
    [advanceTreeDepth]: if [level_end d] is the exclusive end of BFS level [d] (starting
    at [level_end 1 = root_count] and advancing by [claim_end] across each level),
    then every node below [level_end d] has true tree depth at most [d].

    Takes [level_end] ([nat -> nat]) which maps depth [d] to the exclusive end index of
    level [d].
  *)
  Definition bfs_level_spec (level_end : nat -> nat) : Prop :=
    level_end 0 = 0 /\
    level_end 1 = root_count /\
    (forall d, level_end d <= level_end (S d)) /\
    (forall d p v,
      p < level_end d ->
      bfs_child p v ->
      v < level_end (S d)).

  (**
    [bfs_level_depth_conservative] proves that every node with true tree depth [d] lies
    strictly below [level_end d], so any node at or above [level_end d] has BFS depth
    strictly greater than [d]. Equivalently, the BFS level counter is a conservative
    upper bound on true tree depth.

    Takes [level_end] ([nat -> nat]) which satisfies [bfs_level_spec].
    Takes [v] ([nat]) which is a tree node.
    Takes [d] ([nat]) which is the true tree depth of [v].
  *)
  Theorem bfs_level_depth_conservative :
    forall level_end v d,
      bfs_level_spec level_end ->
      tree_depth v d ->
      v < level_end d.
  Proof.
    intros level_end v d Hspec Htd.
    destruct Hspec as [H0 [H1 [Hmono Hstep]]].
    induction Htd as [r Hr Hnode_bound | p v d Htd IH Hchild].
    - rewrite H1.
      exact Hr.
    - exact (Hstep d p v IH Hchild).
  Qed.

  (**
    [bfs_depth_step_sound] justifies [advanceTreeDepth]: incrementing a positive depth
    bounded by [maxDepth] either stays within [maxDepth] or signals [ErrLimitExceeded].

    Takes [depth] ([Z]) which is the current level depth.
    Takes [maxDepth] ([Z]) which is the configured depth limit.
  *)
  Theorem bfs_depth_step_sound :
    forall depth maxDepth : Z,
      (1 <= depth)%Z ->
      (depth <= maxDepth)%Z ->
      (depth + 1 <= maxDepth \/ depth + 1 > maxDepth)%Z.
  Proof.
    intros depth maxDepth Hge1 Hle.
    lia.
  Qed.

End BFSTreeVerification.
