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

From Stdlib Require Import ZArith Bool List Lia PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(**
  [EpochSpan] records the wire byte range of one record layout epoch.
*)
Record EpochSpan : Type := mkEpochSpan {
  (**
    [epoch_start] is the inclusive starting byte offset of the epoch.
  *)
  epoch_start : Z;

  (**
    [epoch_end] is the exclusive ending byte offset of the epoch.
  *)
  epoch_end   : Z
}.

(**
  [epoch_span_wf] states that an epoch span has non-negative aligned bounds.

  Takes [span] ([EpochSpan]) which is the epoch byte span.
*)
Definition epoch_span_wf (span : EpochSpan) : Prop :=
  0 <= epoch_start span /\
  epoch_start span <= epoch_end span /\
  Z.modulo (epoch_end span) 8 = 0.

(**
  [epoch_prefix_compat] holds when every published epoch retains its exact start and end
  byte offsets in the proposed schema.

  Takes [old_epochs] ([list EpochSpan]) which lists published epochs.
  Takes [new_epochs] ([list EpochSpan]) which lists proposed epochs.
*)
Definition epoch_prefix_compat (old_epochs new_epochs : list EpochSpan) : Prop :=
  (length old_epochs <= length new_epochs)%nat /\
  forall index,
    (index < length old_epochs)%nat ->
    nth_error old_epochs index = nth_error new_epochs index.

(**
  [epoch_prefix_compat_b] is the computable prefix-equality check matching
  [checkRecordEpochsCompatibility].

  Takes [old_epochs] ([list EpochSpan]) which lists published epochs.
  Takes [new_epochs] ([list EpochSpan]) which lists proposed epochs.
*)
Fixpoint epoch_prefix_compat_b (old_epochs new_epochs : list EpochSpan) : bool :=
  match old_epochs, new_epochs with
  | [], _ => true
  | _ :: _, [] => false
  | o :: os, n :: ns =>
      (epoch_start o =? epoch_start n) &&
      (epoch_end o =? epoch_end n) &&
      epoch_prefix_compat_b os ns
  end.

(**
  [epoch_span_eq_of_fields] proves equality of [EpochSpan] from its fields.
*)
Lemma epoch_span_eq_of_fields :
  forall a b : EpochSpan,
    epoch_start a = epoch_start b ->
    epoch_end a = epoch_end b ->
    a = b.
Proof.
  intros [as_ ae] [bs be] Hs He.
  cbn in Hs, He.
  subst.
  reflexivity.
Qed.

(**
  [epoch_prefix_compat_b_iff] proves that [epoch_prefix_compat_b] decides
  [epoch_prefix_compat].

  Takes [old_epochs] ([list EpochSpan]) which lists published epochs.
  Takes [new_epochs] ([list EpochSpan]) which lists proposed epochs.
*)
Theorem epoch_prefix_compat_b_iff :
  forall old_epochs new_epochs,
    epoch_prefix_compat_b old_epochs new_epochs = true <->
    epoch_prefix_compat old_epochs new_epochs.
Proof.
  induction old_epochs as [| o os IH]; intros new_epochs.
  - unfold epoch_prefix_compat.
    cbn.
    split.
    + intros _.
      split; [lia | intros index Hlt; lia].
    + intros _.
      reflexivity.
  - destruct new_epochs as [| n ns].
    + unfold epoch_prefix_compat.
      cbn.
      split; [discriminate | intros [Hle _]; lia].
    + cbn.
      rewrite !Bool.andb_true_iff, !Z.eqb_eq, IH.
      unfold epoch_prefix_compat.
      split.
      * intros [[Hs He] [Hlength Hnth]].
        assert (Hon : o = n) by (apply epoch_span_eq_of_fields; assumption).
        subst n.
        split; [cbn; lia |].
        intros [| index] Hlt.
        -- reflexivity.
        -- cbn in *.
           apply Hnth.
           lia.
      * intros [Hlength Hnth].
        assert (H0 : nth_error (o :: os) 0 = nth_error (n :: ns) 0).
        { apply Hnth.
          cbn.
          lia. }
        cbn in H0.
        injection H0 as Hon.
        subst n.
        repeat split; try reflexivity; [cbn in Hlength; lia |].
        intros index Hlt.
        apply (Hnth (S index)).
        cbn.
        lia.
Qed.

(**
  [epoch_prefix_compat_refl] shows that every epoch table is compatible with itself.
*)
Theorem epoch_prefix_compat_refl :
  forall epochs, epoch_prefix_compat epochs epochs.
Proof.
  intros epochs.
  unfold epoch_prefix_compat.
  split; [lia | intros; reflexivity].
Qed.

(**
  [epoch_prefix_compat_trans] shows that epoch prefix compatibility composes across
  schema revisions.
*)
Theorem epoch_prefix_compat_trans :
  forall e1 e2 e3,
    epoch_prefix_compat e1 e2 ->
    epoch_prefix_compat e2 e3 ->
    epoch_prefix_compat e1 e3.
Proof.
  intros e1 e2 e3 [Hlen12 Hnth12] [Hlen23 Hnth23].
  unfold epoch_prefix_compat.
  split; [lia |].
  intros index Hlt.
  rewrite (Hnth12 index Hlt).
  apply Hnth23.
  lia.
Qed.

(**
  [epoch_prefix_compat_app] shows that appending new epochs preserves compatibility with
  the published prefix.
*)
Theorem epoch_prefix_compat_app :
  forall old_epochs extra,
    epoch_prefix_compat old_epochs (old_epochs ++ extra).
Proof.
  intros old_epochs extra.
  unfold epoch_prefix_compat.
  split.
  - rewrite length_app.
    lia.
  - intros index Hlt.
    symmetry.
    apply nth_error_app1.
    exact Hlt.
Qed.

(**
  [epoch_prefix_compat_anti_shrink] proves that shrinking the epoch count is never
  compatible.
*)
Theorem epoch_prefix_compat_anti_shrink :
  forall old_epochs new_epochs,
    (length new_epochs < length old_epochs)%nat ->
    ~ epoch_prefix_compat old_epochs new_epochs.
Proof.
  intros old_epochs new_epochs Hlt [Hle _].
  lia.
Qed.

(**
  [strictly_increasing] states that adjacent elements in [places] strictly increase.

  Takes [places] ([list Z]) which holds positions in verification order.
*)
Fixpoint strictly_increasing (places : list Z) : Prop :=
  match places with
  | [] => True
  | [_] => True
  | x :: ((y :: _) as rest) => x < y /\ strictly_increasing rest
  end.

(**
  [strictly_increasing_b] decides [strictly_increasing].

  Takes [places] ([list Z]) which holds positions in verification order.
*)
Fixpoint strictly_increasing_b (places : list Z) : bool :=
  match places with
  | [] => true
  | [_] => true
  | x :: ((y :: _) as rest) => (x <? y) && strictly_increasing_b rest
  end.

(**
  [strictly_increasing_b_iff] relates [strictly_increasing_b] to [strictly_increasing].
*)
Theorem strictly_increasing_b_iff :
  forall places,
    strictly_increasing_b places = true <-> strictly_increasing places.
Proof.
  induction places as [| x rest IH].
  - cbn.
    tauto.
  - destruct rest as [| y ys].
    + cbn.
      tauto.
    + change (strictly_increasing_b (x :: y :: ys))
        with ((x <? y) && strictly_increasing_b (y :: ys)).
      change (strictly_increasing (x :: y :: ys))
        with (x < y /\ strictly_increasing (y :: ys)).
      rewrite Bool.andb_true_iff, Z.ltb_lt, IH.
      tauto.
Qed.

(**
  [strictly_increasing_head_lt] proves that the head of a strictly increasing list is
  strictly less than every element in its tail.
*)
Lemma strictly_increasing_head_lt :
  forall x xs y,
    strictly_increasing (x :: xs) ->
    In y xs ->
    x < y.
Proof.
  intros x xs.
  revert x.
  induction xs as [| z zs IH]; intros x y Hinc Hin.
  - contradiction.
  - destruct Hinc as [Hxz Hrest].
    destruct Hin as [Hzy | Hinz].
    + subst.
      exact Hxz.
    + specialize (IH z y Hrest Hinz).
      lia.
Qed.

(**
  [strictly_increasing_all_pairs] characterises [strictly_increasing] by all index pairs
  [i < j].
*)
Theorem strictly_increasing_all_pairs :
  forall xs,
    strictly_increasing xs <->
    forall i j x y,
      (i < j)%nat ->
      nth_error xs i = Some x ->
      nth_error xs j = Some y ->
      x < y.
Proof.
  induction xs as [| a rest IH].
  - split.
    + intros _ i j x y _ Hi _.
      destruct i; discriminate Hi.
    + intros _.
      exact I.
  - split.
    + intros Hinc i j x y Hlt Hi Hj.
      destruct i as [| i']; destruct j as [| j']; try lia.
      * cbn in Hi, Hj.
        injection Hi as <-.
        apply (strictly_increasing_head_lt a rest y Hinc).
        eapply nth_error_In.
        exact Hj.
      * cbn in Hi, Hj.
        assert (Hrest : strictly_increasing rest).
        { destruct rest; [exact I | exact (proj2 Hinc)]. }
        apply (proj1 IH Hrest i' j' x y); [lia | exact Hi | exact Hj].
    + intros Hall.
      destruct rest as [| b bs].
      * exact I.
      * split.
        -- apply (Hall 0%nat 1%nat a b); [lia | reflexivity | reflexivity].
        -- apply (proj2 IH).
           intros i j x y Hlt Hi Hj.
           apply (Hall (S i) (S j) x y); [lia | exact Hi | exact Hj].
Qed.

(**
  [owner_order_preserved] states that two owners keep their relative verification order
  between revisions.

  Takes [prev_place] ([nat -> Z]) which maps an owner ID to its published place.
  Takes [curr_place] ([nat -> Z]) which maps an owner ID to its proposed place.
  Takes [owners] ([list nat]) which lists shared owners of one target table.
*)
Definition owner_order_preserved
  (prev_place curr_place : nat -> Z)
  (owners : list nat) : Prop :=
  forall a b,
    In a owners ->
    In b owners ->
    prev_place a < prev_place b ->
    curr_place a < curr_place b.

(**
  [owner_order_preserved_refl] proves reflexivity of owner-order preservation.
*)
Theorem owner_order_preserved_refl :
  forall place owners,
    owner_order_preserved place place owners.
Proof.
  intros place owners a b _ _ Hlt.
  exact Hlt.
Qed.

(**
  [owner_order_preserved_trans] proves transitivity of owner-order preservation across
  schema revisions.
*)
Theorem owner_order_preserved_trans :
  forall p1 p2 p3 owners,
    owner_order_preserved p1 p2 owners ->
    owner_order_preserved p2 p3 owners ->
    owner_order_preserved p1 p3 owners.
Proof.
  intros p1 p2 p3 owners H12 H23 a b Ha Hb Hlt.
  apply (H23 a b Ha Hb).
  apply (H12 a b Ha Hb Hlt).
Qed.

(**
  [owner_order_preserved_sublist] shows that preservation on a superset of owners
  implies preservation on any subset.
*)
Theorem owner_order_preserved_sublist :
  forall prev_place curr_place sub sup,
    (forall x, In x sub -> In x sup) ->
    owner_order_preserved prev_place curr_place sup ->
    owner_order_preserved prev_place curr_place sub.
Proof.
  intros prev_place curr_place sub sup Hsub Hpres a b Ha Hb Hlt.
  apply (Hpres a b (Hsub a Ha) (Hsub b Hb) Hlt).
Qed.

(**
  [owner_order_sorted_sound] proves that checking adjacent [curr_place] entries after
  sorting owners strictly by [prev_place] is sound for all-pairs
  [owner_order_preserved].
*)
Theorem owner_order_sorted_sound :
  forall prev_place curr_place owners,
    strictly_increasing (map prev_place owners) ->
    strictly_increasing (map curr_place owners) ->
    owner_order_preserved prev_place curr_place owners.
Proof.
  intros prev_place curr_place owners Hprev Hcurr a b Ha Hb Hlt.
  apply In_nth_error in Ha as [ia Hia].
  apply In_nth_error in Hb as [ib Hib].
  destruct (Nat.lt_trichotomy ia ib) as [Hlt_i | [Heq_i | Hgt_i]].
  - apply (proj1 (strictly_increasing_all_pairs _) Hcurr ia ib _ _ Hlt_i).
    + rewrite nth_error_map, Hia.
      reflexivity.
    + rewrite nth_error_map, Hib.
      reflexivity.
  - subst ib.
    rewrite Hia in Hib.
    injection Hib as <-.
    lia.
  - assert (Hba : prev_place b < prev_place a).
    { apply (proj1 (strictly_increasing_all_pairs _) Hprev ib ia _ _ Hgt_i).
      - rewrite nth_error_map, Hib.
        reflexivity.
      - rewrite nth_error_map, Hia.
        reflexivity. }
    lia.
Qed.

(**
  [CompPriority] mirrors [schema.componentPriority].
*)
Record CompPriority : Type := mkCompPriority {
  (**
    [cp_root] marks whether the component contains the schema root.
  *)
  cp_root    : bool;

  (**
    [cp_section] is the earliest section identifier in the component.
  *)
  cp_section : Z;

  (**
    [cp_index] is the deterministic declaration tie-breaker index.
  *)
  cp_index   : Z
}.

(**
  [cp_before] mirrors [componentPriority.before] in [internal/schema/graph.go].

  Takes [item] ([CompPriority]) which is the receiver priority.
  Takes [other] ([CompPriority]) which is the competing priority.
*)
Definition cp_before (item other : CompPriority) : bool :=
  if Bool.eqb (cp_root item) (cp_root other) then
    if Z.eqb (cp_section item) (cp_section other) then
      Z.ltb (cp_index item) (cp_index other)
    else
      Z.ltb (cp_section item) (cp_section other)
  else
    cp_root item.

(**
  [cp_lt] is the propositional strict order induced by [cp_before].

  Takes [left] ([CompPriority]) which is the first component priority.
  Takes [right] ([CompPriority]) which is the second component priority.
*)
Definition cp_lt (left right : CompPriority) : Prop :=
  cp_before left right = true.

(**
  [cp_lt_irrefl] proves irreflexivity of [cp_before].
*)
Theorem cp_lt_irrefl : forall a, ~ cp_lt a a.
Proof.
  intros [r s i].
  unfold cp_lt, cp_before.
  cbn.
  rewrite Bool.eqb_reflx, Z.eqb_refl, Z.ltb_irrefl.
  discriminate.
Qed.

(**
  [cp_lt_asym] proves asymmetry of [cp_before].
*)
Theorem cp_lt_asym : forall a b, cp_lt a b -> ~ cp_lt b a.
Proof.
  intros [ra sa ia] [rb sb ib].
  unfold cp_lt, cp_before.
  cbn.
  destruct ra, rb; cbn; try discriminate.
  - destruct (sa =? sb) eqn:Hs.
    + apply Z.eqb_eq in Hs.
      subst sb.
      rewrite Z.eqb_refl, !Z.ltb_lt.
      lia.
    + rewrite Z.eqb_sym, Hs, !Z.ltb_lt.
      lia.
  - destruct (sa =? sb) eqn:Hs.
    + apply Z.eqb_eq in Hs.
      subst sb.
      rewrite Z.eqb_refl, !Z.ltb_lt.
      lia.
    + rewrite Z.eqb_sym, Hs, !Z.ltb_lt.
      lia.
Qed.

(**
  [cp_lt_trans] proves transitivity of [cp_before].
*)
Theorem cp_lt_trans : forall a b c, cp_lt a b -> cp_lt b c -> cp_lt a c.
Proof.
  intros [ra sa ia] [rb sb ib] [rc sc ic].
  unfold cp_lt, cp_before.
  cbn.
  destruct ra, rb, rc; cbn; try discriminate; try reflexivity.
  - destruct (sa =? sb) eqn:Hab; destruct (sb =? sc) eqn:Hbc.
    + apply Z.eqb_eq in Hab, Hbc.
      subst.
      rewrite Z.eqb_refl, !Z.ltb_lt.
      lia.
    + apply Z.eqb_eq in Hab.
      subst.
      rewrite Hbc, !Z.ltb_lt.
      lia.
    + apply Z.eqb_eq in Hbc.
      subst.
      rewrite Hab, !Z.ltb_lt.
      lia.
    + rewrite !Z.ltb_lt.
      intros H1 H2.
      destruct (sa =? sc) eqn:Hac.
      * apply Z.eqb_eq in Hac.
        lia.
      * apply Z.ltb_lt.
        lia.
  - destruct (sa =? sb) eqn:Hab; destruct (sb =? sc) eqn:Hbc.
    + apply Z.eqb_eq in Hab, Hbc.
      subst.
      rewrite Z.eqb_refl, !Z.ltb_lt.
      lia.
    + apply Z.eqb_eq in Hab.
      subst.
      rewrite Hbc, !Z.ltb_lt.
      lia.
    + apply Z.eqb_eq in Hbc.
      subst.
      rewrite Hab, !Z.ltb_lt.
      lia.
    + rewrite !Z.ltb_lt.
      intros H1 H2.
      destruct (sa =? sc) eqn:Hac.
      * apply Z.eqb_eq in Hac.
        lia.
      * apply Z.ltb_lt.
        lia.
Qed.

(**
  [cp_lt_trichotomy] proves totality (trichotomy) of [cp_before].
*)
Theorem cp_lt_trichotomy :
  forall a b, cp_lt a b \/ a = b \/ cp_lt b a.
Proof.
  intros [ra sa ia] [rb sb ib].
  unfold cp_lt, cp_before.
  cbn.
  destruct ra, rb; cbn.
  - destruct (Z.lt_trichotomy sa sb) as [Hs | [Hs | Hs]].
    + left.
      destruct (sa =? sb) eqn:He; [apply Z.eqb_eq in He; lia |].
      apply Z.ltb_lt.
      exact Hs.
    + subst sb.
      rewrite Z.eqb_refl.
      destruct (Z.lt_trichotomy ia ib) as [Hi | [Hi | Hi]].
      * left.
        apply Z.ltb_lt.
        exact Hi.
      * subst ib.
        right.
        left.
        reflexivity.
      * right.
        right.
        apply Z.ltb_lt.
        exact Hi.
    + right.
      right.
      destruct (sb =? sa) eqn:He; [apply Z.eqb_eq in He; lia |].
      apply Z.ltb_lt.
      exact Hs.
  - left.
    reflexivity.
  - right.
    right.
    reflexivity.
  - destruct (Z.lt_trichotomy sa sb) as [Hs | [Hs | Hs]].
    + left.
      destruct (sa =? sb) eqn:He; [apply Z.eqb_eq in He; lia |].
      apply Z.ltb_lt.
      exact Hs.
    + subst sb.
      rewrite Z.eqb_refl.
      destruct (Z.lt_trichotomy ia ib) as [Hi | [Hi | Hi]].
      * left.
        apply Z.ltb_lt.
        exact Hi.
      * subst ib.
        right.
        left.
        reflexivity.
      * right.
        right.
        apply Z.ltb_lt.
        exact Hi.
    + right.
      right.
      destruct (sb =? sa) eqn:He; [apply Z.eqb_eq in He; lia |].
      apply Z.ltb_lt.
      exact Hs.
Qed.

(**
  [cp_before_root_first] shows that any root-bearing component precedes any non-root
  component regardless of section ID or index.
*)
Theorem cp_before_root_first :
  forall a b,
    cp_root a = true ->
    cp_root b = false ->
    cp_lt a b.
Proof.
  intros a b Ha Hb.
  unfold cp_lt, cp_before.
  rewrite Ha, Hb.
  reflexivity.
Qed.

(**
  [is_topo_order] states that [order] has no duplicate vertices and emits the source of
  every directed edge before its destination whenever both appear.

  Takes [adj] ([nat -> list nat]) which lists outgoing neighbours.
  Takes [order] ([list nat]) which is the emitted vertex sequence.
*)
Definition is_topo_order (adj : nat -> list nat) (order : list nat) : Prop :=
  NoDup order /\
  forall i j u v,
    nth_error order i = Some u ->
    nth_error order j = Some v ->
    In v (adj u) ->
    (i < j)%nat.

(**
  [kahn_ready] states that every predecessor of [v] among [verts] has already been
  emitted in [emitted].

  Takes [verts] ([list nat]) which is the finite vertex universe.
  Takes [adj] ([nat -> list nat]) which lists outgoing neighbours.
  Takes [emitted] ([list nat]) which lists vertices emitted so far.
  Takes [v] ([nat]) which is the candidate ready vertex.
*)
Definition kahn_ready
  (verts : list nat)
  (adj : nat -> list nat)
  (emitted : list nat)
  (v : nat) : Prop :=
  forall p, In p verts -> In v (adj p) -> In p emitted.

(**
  [kahn_valid_prefix] captures the step invariant of Kahn's algorithm: each emitted
  vertex is fresh, belongs to [verts], and was ready given all previously emitted
  vertices.

  Takes [verts] ([list nat]) which is the vertex universe.
  Takes [adj] ([nat -> list nat]) which lists outgoing neighbours.
  Takes [order] ([list nat]) which is the emitted vertex prefix.
*)
Inductive kahn_valid_prefix
  (verts : list nat)
  (adj : nat -> list nat) : list nat -> Prop :=
  (**
    [kahn_prefix_nil] accepts the empty prefix before any vertex is emitted.
  *)
  | kahn_prefix_nil :
      kahn_valid_prefix verts adj []

  (**
    [kahn_prefix_snoc] extends a valid prefix with a fresh ready vertex from [verts].
  *)
  | kahn_prefix_snoc :
      forall prefix u,
        kahn_valid_prefix verts adj prefix ->
        In u verts ->
        ~ In u prefix ->
        kahn_ready verts adj prefix u ->
        kahn_valid_prefix verts adj (prefix ++ [u]).

(**
  [kahn_valid_prefix_in_verts] shows every emitted vertex belongs to [verts].
*)
Lemma kahn_valid_prefix_in_verts :
  forall verts adj order u,
    kahn_valid_prefix verts adj order ->
    In u order ->
    In u verts.
Proof.
  intros verts adj order u Hvalid.
  induction Hvalid as [| prefix w Hpref IH Hwin Hfresh Hready]; intros Hin.
  - contradiction.
  - apply in_app_or in Hin as [Hp | [-> | []]].
    + exact (IH Hp).
    + exact Hwin.
Qed.

(**
  [kahn_valid_prefix_nodup] proves that a valid Kahn trace contains no duplicate
  vertices.
*)
Lemma kahn_valid_prefix_nodup :
  forall verts adj order,
    kahn_valid_prefix verts adj order ->
    NoDup order.
Proof.
  intros verts adj order Hvalid.
  induction Hvalid as [| prefix w Hpref IH _ Hfresh _].
  - constructor.
  - clear Hpref.
    induction prefix as [| x xs IHxs].
    + cbn.
      constructor; [intro H; exact H | constructor].
    + cbn.
      inversion IH as [| ? ? Hnx Hnd]; subst.
      constructor.
      * intro Hin.
        apply in_app_or in Hin as [H1 | [H2 | []]].
        -- exact (Hnx H1).
        -- apply Hfresh.
           left.
           symmetry.
           exact H2.
      * apply IHxs.
        -- intro Hin.
           apply Hfresh.
           right.
           exact Hin.
        -- exact Hnd.
Qed.

(**
  [kahn_valid_prefix_sound] proves that every valid Kahn trace is a valid topological
  order on the condensation DAG.

  Takes [verts] ([list nat]) which is the finite vertex universe.
  Takes [adj] ([nat -> list nat]) which lists outgoing condensation edges.
  Takes [order] ([list nat]) which is the Kahn output order.
*)
Theorem kahn_valid_prefix_sound :
  forall verts adj order,
    (forall u, ~ In u (adj u)) ->
    kahn_valid_prefix verts adj order ->
    is_topo_order adj order.
Proof.
  intros verts adj order Hirrefl Hvalid.
  split; [apply (kahn_valid_prefix_nodup verts adj order Hvalid) |].
  induction Hvalid as [| prefix w Hpref IH Hwin Hfresh Hready].
  - intros i j u v Hi _ _.
    destruct i; discriminate Hi.
  - intros i j u v Hi Hj Hedge.
    destruct (Nat.lt_trichotomy i (length prefix)) as [Hi_lt | [Hi_eq | Hi_gt]].
    + rewrite nth_error_app1 in Hi by exact Hi_lt.
      destruct (Nat.lt_trichotomy j (length prefix)) as [Hj_lt | [Hj_eq | Hj_gt]].
      * rewrite nth_error_app1 in Hj by exact Hj_lt.
        exact (IH i j u v Hi Hj Hedge).
      * lia.
      * rewrite nth_error_app2 in Hj by lia.
        destruct (j - length prefix)%nat as [| k] eqn:Hdiff; [lia |].
        cbn in Hj.
        destruct k; discriminate Hj.
    + subst i.
      rewrite nth_error_app2 in Hi by lia.
      replace (length prefix - length prefix)%nat with 0%nat in Hi by lia.
      cbn in Hi.
      injection Hi as <-.
      destruct (Nat.lt_trichotomy j (length prefix)) as [Hj_lt | [Hj_eq | Hj_gt]].
      * exfalso.
        rewrite nth_error_app1 in Hj by exact Hj_lt.
        assert (Hvin : In v prefix) by (eapply nth_error_In; exact Hj).
        assert (Hclosed : forall x p,
          kahn_valid_prefix verts adj prefix ->
          In x prefix ->
          In p verts ->
          In x (adj p) ->
          In p prefix).
        { clear -Hpref.
          intros x p Hcur.
          induction Hcur as [| q z Hq IHq _ _ Hrq]; intros Hxin Hpin Hedge'.
          - contradiction.
          - apply in_app_or in Hxin as [Hxq | [<- | []]].
            + apply in_or_app.
              left.
              exact (IHq Hq Hxq Hpin Hedge').
            + apply in_or_app.
              left.
              exact (Hrq p Hpin Hedge'). }
        apply Hfresh.
        exact (Hclosed v w Hpref Hvin Hwin Hedge).
      * subst j.
        rewrite nth_error_app2 in Hj by lia.
        replace (length prefix - length prefix)%nat with 0%nat in Hj by lia.
        cbn in Hj.
        injection Hj as <-.
        exfalso.
        exact (Hirrefl w Hedge).
      * rewrite nth_error_app2 in Hj by lia.
        destruct (j - length prefix)%nat as [| k] eqn:Hdiff; [lia |].
        cbn in Hj.
        destruct k; discriminate Hj.
    + rewrite nth_error_app2 in Hi by lia.
      destruct (i - length prefix)%nat as [| k] eqn:Hdiff; [lia |].
      cbn in Hi.
      destruct k; discriminate Hi.
Qed.

(**
  [unemitted_preds] counts the predecessors of [vertex] among [vertices] that have not
  yet been emitted in [emitted].

  Takes [vertices] ([list nat]) which is the finite vertex universe.
  Takes [adjacency] ([nat -> list nat]) which lists outgoing neighbours.
  Takes [emitted] ([list nat]) which lists vertices already emitted.
  Takes [vertex] ([nat]) which is the candidate vertex.
*)
Definition unemitted_preds
  (vertices : list nat)
  (adjacency : nat -> list nat)
  (emitted : list nat)
  (vertex : nat) : nat :=
  length (filter (fun predecessor =>
    negb (existsb (Nat.eqb predecessor) emitted) &&
    existsb (Nat.eqb vertex) (adjacency predecessor)) vertices).

(**
  [unemitted_preds_zero_iff_ready] proves that a vertex has zero unemitted predecessors
  iff [kahn_ready] holds.
*)
Theorem unemitted_preds_zero_iff_ready :
  forall verts adj emitted v,
    unemitted_preds verts adj emitted v = 0%nat <->
    kahn_ready verts adj emitted v.
Proof.
  intros verts adj emitted v.
  unfold unemitted_preds, kahn_ready.
  split.
  - intros Hlength p Hpin Hedge.
    destruct (existsb (Nat.eqb p) emitted) eqn:Hex.
    + apply existsb_exists in Hex as [q [Hqin Hpq]].
      apply Nat.eqb_eq in Hpq.
      subst q.
      exact Hqin.
    + exfalso.
      assert (Hfilt : In p (filter (fun q =>
        negb (existsb (Nat.eqb q) emitted) && existsb (Nat.eqb v) (adj q)) verts)).
      { apply filter_In.
        split; [exact Hpin |].
        rewrite Hex.
        cbn.
        apply existsb_exists.
        exists v.
        split; [exact Hedge | apply Nat.eqb_refl]. }
      destruct (filter _ verts) eqn:Hf.
      * contradiction.
      * cbn in Hlength.
        discriminate Hlength.
  - intros Hready.
    destruct (filter (fun q =>
      negb (existsb (Nat.eqb q) emitted) && existsb (Nat.eqb v) (adj q)) verts)
      as [| p ps] eqn:Hf.
    + reflexivity.
    + exfalso.
      assert (Hin : In p (filter (fun q =>
        negb (existsb (Nat.eqb q) emitted) && existsb (Nat.eqb v) (adj q)) verts)).
      { rewrite Hf.
        left.
        reflexivity. }
      apply filter_In in Hin as [Hpin Hcond].
      apply Bool.andb_true_iff in Hcond as [Hnot Hhas].
      apply Bool.negb_true_iff in Hnot.
      apply existsb_exists in Hhas as [w [Hwin Hvw]].
      apply Nat.eqb_eq in Hvw.
      subst w.
      pose proof (Hready p Hpin Hwin) as Hpem.
      assert (Htrue : existsb (Nat.eqb p) emitted = true).
      { apply existsb_exists.
        exists p.
        split; [exact Hpem | apply Nat.eqb_refl]. }
      congruence.
Qed.

(**
  [canonical_domain_tag] is the byte sequence ["PWK1-CANON-v1\x00"].
*)
Definition canonical_domain_tag : list Z :=
  [80; 87; 75; 49; 45; 67; 65; 78; 79; 78; 45; 118; 49; 0].

(**
  [lineage_domain_tag] is the byte sequence ["PWK1-LINEAGE-v1\x00"].
*)
Definition lineage_domain_tag : list Z :=
  [80; 87; 75; 49; 45; 76; 73; 78; 69; 65; 71; 69; 45; 118; 49; 0].

(**
  [canonical_lineage_domain_disjoint] proves that no canonical AST byte stream can ever
  equal a lineage AST byte stream.

  Takes [body_canonical] ([list Z]) which is any canonical AST body.
  Takes [body_lineage] ([list Z]) which is any lineage AST body.
*)
Theorem canonical_lineage_domain_disjoint :
  forall body_canonical body_lineage,
    canonical_domain_tag ++ body_canonical <> lineage_domain_tag ++ body_lineage.
Proof.
  intros body_canonical body_lineage Heq.
  unfold canonical_domain_tag, lineage_domain_tag in Heq.
  cbn in Heq.
  injection Heq as H5.
  lia.
Qed.

(**
  [encode_u32_le] encodes a 32-bit unsigned integer as four little-endian bytes,
  mirroring [astWriter.writeUint32].

  Takes [value] ([Z]) which is the 32-bit unsigned integer.
*)
Definition encode_u32_le (value : Z) : list Z :=
  [Z.modulo value 256;
   Z.modulo (value / 256) 256;
   Z.modulo (value / 65536) 256;
   Z.modulo (value / 16777216) 256].

(**
  [decode_u32_le] reconstructs a 32-bit unsigned integer from four little-endian bytes.

  Takes [byte0] ([Z]) which is the least significant byte.
  Takes [byte1] ([Z]) which is the second byte.
  Takes [byte2] ([Z]) which is the third byte.
  Takes [byte3] ([Z]) which is the most significant byte.
*)
Definition decode_u32_le (byte0 byte1 byte2 byte3 : Z) : Z :=
  byte0 + 256 * (byte1 + 256 * (byte2 + 256 * byte3)).

(**
  [decode_encode_u32_le] proves round-trip invertibility of [encode_u32_le].
*)
Lemma decode_encode_u32_le :
  forall n,
    0 <= n < 4294967296 ->
    decode_u32_le
      (Z.modulo n 256)
      (Z.modulo (n / 256) 256)
      (Z.modulo (n / 65536) 256)
      (Z.modulo (n / 16777216) 256) = n.
Proof.
  intros n Hn.
  unfold decode_u32_le.
  assert (H0 : n = 256 * (n / 256) + n mod 256) by (apply Z.div_mod; lia).
  assert (H1 : n / 256 = 256 * ((n / 256) / 256) + (n / 256) mod 256)
    by (apply Z.div_mod; lia).
  assert (H2 : n / 65536 = 256 * ((n / 65536) / 256) + (n / 65536) mod 256)
    by (apply Z.div_mod; lia).
  rewrite Z.div_div in H1 by lia.
  change (256 * 256) with 65536 in H1.
  rewrite Z.div_div in H2 by lia.
  change (65536 * 256) with 16777216 in H2.
  assert (H3 : (n / 16777216) mod 256 = n / 16777216).
  { apply Z.mod_small.
    split; [apply Z.div_pos; lia |].
    apply Z.div_lt_upper_bound; lia. }
  lia.
Qed.

(**
  [encode_u32_le_prefix_free] proves that 4-byte little-endian frames are prefix-free
  and injective on [0 <= n < 2^32].
*)
Theorem encode_u32_le_prefix_free :
  forall a b r1 r2,
    0 <= a < 4294967296 ->
    0 <= b < 4294967296 ->
    encode_u32_le a ++ r1 = encode_u32_le b ++ r2 ->
    a = b /\ r1 = r2.
Proof.
  intros a b r1 r2 Ha Hb Heq.
  unfold encode_u32_le in Heq.
  cbn in Heq.
  injection Heq as H0 H1 H2 H3 Hr.
  split; [| exact Hr].
  rewrite <- (decode_encode_u32_le a Ha).
  rewrite <- (decode_encode_u32_le b Hb).
  rewrite H0, H1, H2, H3.
  reflexivity.
Qed.

(**
  [encode_len_prefixed] mirrors [astWriter.writeString]: a 4-byte little-endian length
  prefix followed by the payload bytes.

  Takes [payload] ([list Z]) which holds the encoded bytes.
*)
Definition encode_len_prefixed (payload : list Z) : list Z :=
  encode_u32_le (Z.of_nat (length payload)) ++ payload.

(**
  [app_eq_of_length_eq] splits an equality of list concatenations whose left halves have
  equal length.
*)
Lemma app_eq_of_length_eq :
  forall (A : Type) (l1 l2 r1 r2 : list A),
    length l1 = length l2 ->
    l1 ++ r1 = l2 ++ r2 ->
    l1 = l2 /\ r1 = r2.
Proof.
  intros A l1.
  induction l1 as [| x xs IH]; intros [| y ys] r1 r2 Hlength Heq; cbn in *.
  - split; [reflexivity | exact Heq].
  - discriminate Hlength.
  - discriminate Hlength.
  - injection Heq as <- Htail.
    destruct (IH ys r1 r2 ltac:(lia) Htail) as [-> ->].
    split; reflexivity.
Qed.

(**
  [encode_len_prefixed_prefix_free] proves that [astWriter] length-prefixed fields are
  prefix-free and unambiguous.
*)
Theorem encode_len_prefixed_prefix_free :
  forall p1 p2 r1 r2,
    Z.of_nat (length p1) < 4294967296 ->
    Z.of_nat (length p2) < 4294967296 ->
    encode_len_prefixed p1 ++ r1 = encode_len_prefixed p2 ++ r2 ->
    p1 = p2 /\ r1 = r2.
Proof.
  intros p1 p2 r1 r2 Hp1 Hp2 Heq.
  unfold encode_len_prefixed in Heq.
  rewrite <- !app_assoc in Heq.
  apply encode_u32_le_prefix_free in Heq; try lia.
  destruct Heq as [Hlength Hrest].
  apply app_eq_of_length_eq; [lia | exact Hrest].
Qed.

(**
  [encode_root_marker] mirrors [astWriter.writeRootMarker]: byte 0 for a non-root
  record, byte 1 for an epoch-0 root, and byte 2 followed by a little-endian uint32
  epoch for a later root.

  Takes [is_root] ([bool]) which reports whether the record is a schema root.
  Takes [since_epoch] ([Z]) which gives the record's introduction epoch.
*)
Definition encode_root_marker (is_root : bool) (since_epoch : Z) : list Z :=
  if negb is_root then [0]
  else if Z.eqb since_epoch 0 then [1]
  else 2 :: encode_u32_le since_epoch.

(**
  [encode_root_marker_prefix_free] proves that root markers are prefix-free and uniquely
  determine root status and root introduction epoch.
*)
Theorem encode_root_marker_prefix_free :
  forall r1 s1 r2 s2 rest1 rest2,
    (r1 = false -> s1 = 0) ->
    (r2 = false -> s2 = 0) ->
    0 <= s1 < 4294967296 ->
    0 <= s2 < 4294967296 ->
    encode_root_marker r1 s1 ++ rest1 = encode_root_marker r2 s2 ++ rest2 ->
    r1 = r2 /\ s1 = s2 /\ rest1 = rest2.
Proof.
  intros r1 s1 r2 s2 rest1 rest2 Hr1 Hr2 Hs1 Hs2 Heq.
  unfold encode_root_marker in Heq.
  destruct r1, r2; cbn [negb app] in Heq.
  - destruct (s1 =? 0) eqn:E1; destruct (s2 =? 0) eqn:E2; cbn [app] in Heq.
    + apply Z.eqb_eq in E1, E2.
      injection Heq as Hrest.
      repeat split; lia || assumption.
    + discriminate Heq.
    + discriminate Heq.
    + assert (Htail : encode_u32_le s1 ++ rest1 = encode_u32_le s2 ++ rest2)
        by exact (f_equal (@tl Z) Heq).
      apply encode_u32_le_prefix_free in Htail; try lia.
      destruct Htail as [Hs Hrest].
      repeat split; assumption.
  - destruct (s1 =? 0); cbn in Heq; discriminate Heq.
  - destruct (s2 =? 0); cbn in Heq; discriminate Heq.
  - injection Heq as Hrest.
    repeat split; try reflexivity.
    + rewrite (Hr1 eq_refl), (Hr2 eq_refl).
      reflexivity.
    + exact Hrest.
Qed.
