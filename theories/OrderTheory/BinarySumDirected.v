(** Directed sets in a binary coproduct of DCPOs lie in one summand:
    the sum order relates only elements of the same summand, so a
    directed set is all [inl] or all [inr], and in each case it is the
    image of a directed set of the summand whose supremum, injected, is
    its least upper bound.

    Translated from UniMath.OrderTheory.DCPOs.Examples.BinarySums
    (Niels van der Weide), section 1, into the Coq-HoTT foundation.
    Upstream locates the summand by rewriting with equations
    [D i = inl x]; here the propositions [is_inl], [is_inr] of Coq-HoTT
    and the extraction [un_inl], [un_inr] do that work, which makes the
    summand decision [all_inl_or_all_inr] a proposition rather than a
    truncated disjunction.  The DCPO itself is in BinarySumDCPO.v.

    Contents:
    1. Elements of a sum and the sum order
    2. Directed sets in the sum lie in one summand [all_inl_or_all_inr]
    3. The directed set of a summand and its supremum [sum_lub]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Examples.BinarySums
    (section 1); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 755 upstream
    lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs SumPreorder.

Local Open Scope dcpo_scope.

(** * 1. Elements of a sum and the sum order *)

(** Every element of a sum is in one summand or the other. *)
Definition sum_case {X Y : Type} (z : X + Y) : is_inl z + is_inr z :=
  match z with inl _ => inl tt | inr _ => inr tt end.

Lemma un_inl_eq {X Y : Type} (z : X + Y) (w : is_inl z) : z = inl (un_inl z w).
Proof.
  destruct z as [x | y]; [reflexivity | destruct w].
Qed.

Lemma un_inr_eq {X Y : Type} (z : X + Y) (w : is_inr z) : z = inr (un_inr z w).
Proof.
  destruct z as [x | y]; [destruct w | reflexivity].
Qed.

Section BinarySum.

  Context `{Funext} (X Y : DCPO).

  Let R : Relation (X + Y) := sum_rel (dcpo_rel X) (dcpo_rel Y).

  (** Related elements lie in the same summand. *)
  Lemma is_inl_le {a b : X + Y} (p : R a b) (q : is_inl a) : is_inl b.
  Proof.
    destruct a as [x | y], b as [x' | y']; cbn in *.
    - exact tt.
    - destruct p.
    - destruct q.
    - destruct q.
  Qed.

  Lemma is_inl_ge {a b : X + Y} (p : R a b) (q : is_inl b) : is_inl a.
  Proof.
    destruct a as [x | y], b as [x' | y']; cbn in *.
    - exact tt.
    - destruct q.
    - destruct p.
    - destruct q.
  Qed.

  Lemma is_inr_le {a b : X + Y} (p : R a b) (q : is_inr a) : is_inr b.
  Proof.
    destruct a as [x | y], b as [x' | y']; cbn in *.
    - destruct q.
    - destruct q.
    - destruct p.
    - exact tt.
  Qed.

  Lemma is_inr_ge {a b : X + Y} (p : R a b) (q : is_inr b) : is_inr a.
  Proof.
    destruct a as [x | y], b as [x' | y']; cbn in *.
    - destruct q.
    - destruct p.
    - destruct q.
    - exact tt.
  Qed.

  (** * 2. Directed sets in the sum lie in one summand *)

  Section DirectedSetInSum.

    Context (D : DirectedSet R).

    Definition all_inl : Type := forall i, is_inl (ds_map D i).
    Definition all_inr : Type := forall i, is_inr (ds_map D i).

    Lemma not_all_inl_and_inr : all_inl -> all_inr -> Empty.
    Proof.
      intros p q. refine (Trunc_rec _ (ds_inhabited D)). intro i.
      exact (not_is_inl_and_inr' _ (p i) (q i)).
    Qed.

    Local Instance ishprop_all_inl_or_all_inr : IsHProp (all_inl + all_inr) :=
      ishprop_sum _ _ not_all_inl_and_inr.

    Lemma all_inl_or_all_inr : all_inl + all_inr.
    Proof.
      refine (Trunc_rec _ (ds_inhabited D)). intro i.
      destruct (sum_case (ds_map D i)) as [q | q].
      - left. intro j.
        refine (Trunc_rec _ (ds_upper D i j)). intros [k [p1 p2]].
        exact (is_inl_ge p2 (is_inl_le p1 q)).
      - right. intro j.
        refine (Trunc_rec _ (ds_upper D i j)). intros [k [p1 p2]].
        exact (is_inr_ge p2 (is_inr_le p1 q)).
    Qed.

    (** * 3. The directed set of a summand and its supremum *)

    Section Left.

      Context (HD : all_inl).

      Definition left_map (i : ds_index D) : X := un_inl (ds_map D i) (HD i).

      Definition left_map_eq (i : ds_index D) : ds_map D i = inl (left_map i) :=
        un_inl_eq (ds_map D i) (HD i).

      Lemma le_left_map {i j : ds_index D} (p : R (ds_map D i) (ds_map D j))
        : left_map i ⊑ left_map j.
      Proof.
        unfold left_map. revert p. generalize (HD i) (HD j).
        destruct (ds_map D i) as [x | y], (ds_map D j) as [x' | y']; cbn;
          intros w w' p; try destruct w; try destruct w'; exact p.
      Qed.

      Lemma is_directed_left_map : is_directed (dcpo_rel X) left_map.
      Proof.
        split.
        - exact (ds_inhabited D).
        - intros i j. refine (Trunc_rec _ (ds_upper D i j)). intros [k [p1 p2]].
          exact (tr (k; (le_left_map p1, le_left_map p2))).
      Qed.

      Definition left_directed_set : DirectedSet (dcpo_rel X) :=
        Build_DirectedSet _ _ is_directed_left_map.

      Lemma is_lub_left
        : is_least_upperbound R (ds_map D) (inl (dcpo_lub left_directed_set)).
      Proof.
        split.
        - intro i.
          refine (transport (fun z => R z (inl (dcpo_lub left_directed_set)))
                    (left_map_eq i)^ _).
          exact (le_dcpo_lub left_directed_set i).
        - intros [x | y] Hy.
          + apply dcpo_lub_le. intro i.
            exact (transport (fun z => R z (inl x)) (left_map_eq i) (Hy i)).
          + refine (Trunc_rec _ (ds_inhabited D)). intro i.
            exact (transport (fun z => R z (inr y)) (left_map_eq i) (Hy i)).
      Qed.

    End Left.

    Section Right.

      Context (HD : all_inr).

      Definition right_map (i : ds_index D) : Y := un_inr (ds_map D i) (HD i).

      Definition right_map_eq (i : ds_index D) : ds_map D i = inr (right_map i) :=
        un_inr_eq (ds_map D i) (HD i).

      Lemma le_right_map {i j : ds_index D} (p : R (ds_map D i) (ds_map D j))
        : right_map i ⊑ right_map j.
      Proof.
        unfold right_map. revert p. generalize (HD i) (HD j).
        destruct (ds_map D i) as [x | y], (ds_map D j) as [x' | y']; cbn;
          intros w w' p; try destruct w; try destruct w'; exact p.
      Qed.

      Lemma is_directed_right_map : is_directed (dcpo_rel Y) right_map.
      Proof.
        split.
        - exact (ds_inhabited D).
        - intros i j. refine (Trunc_rec _ (ds_upper D i j)). intros [k [p1 p2]].
          exact (tr (k; (le_right_map p1, le_right_map p2))).
      Qed.

      Definition right_directed_set : DirectedSet (dcpo_rel Y) :=
        Build_DirectedSet _ _ is_directed_right_map.

      Lemma is_lub_right
        : is_least_upperbound R (ds_map D) (inr (dcpo_lub right_directed_set)).
      Proof.
        split.
        - intro i.
          refine (transport (fun z => R z (inr (dcpo_lub right_directed_set)))
                    (right_map_eq i)^ _).
          exact (le_dcpo_lub right_directed_set i).
        - intros [x | y] Hy.
          + refine (Trunc_rec _ (ds_inhabited D)). intro i.
            exact (transport (fun z => R z (inl x)) (right_map_eq i) (Hy i)).
          + apply dcpo_lub_le. intro i.
            exact (transport (fun z => R z (inr y)) (right_map_eq i) (Hy i)).
      Qed.

    End Right.

    Definition sum_lub : Lub R (ds_map D).
    Proof.
      destruct all_inl_or_all_inr as [HD | HD].
      - exact (Build_Lub (inl (dcpo_lub (left_directed_set HD))) (is_lub_left HD)).
      - exact (Build_Lub (inr (dcpo_lub (right_directed_set HD))) (is_lub_right HD)).
    Defined. (* data: its value is computed with *)

  End DirectedSetInSum.
End BinarySum.
