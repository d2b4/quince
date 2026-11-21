(** A constructive ordered field is a strictly ordered ring under the
    order "[<] or [=]", with no excluded middle. Let [A] be a
    constructive ordered field ([IsConstructiveOrderedField]) and read
    [x ≤ y] as [lt_or_eq x y], that is [(x < y) + (x = y)]. Then [≤] is
    a partial order, since the strict order is irreflexive and
    transitive; it is compatible with the sum and the product of
    non-negative elements, case by case; and [x < y] holds exactly when
    [x ≤ y] and not [y ≤ x], since the case [x = y] of the second
    contradicts the first. So [A] is a strictly ordered ring of
    Hierarchy/OrderedRing ([IsStrictOrderedRing]) without deciding
    its order, which Hierarchy/ClassicalOrderedField needs for the
    order [~ (y < x)] and Hierarchy/CompleteField for the ordered
    field. The real numbers of Reals/Dedekind take their strictly
    ordered ring from here, so it needs no [ExcludedMiddle].

    Original.

    Contents:
    1. The partial order
    2. The ordered ring and the strictly ordered ring

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring Field
  OrderedRing PseudoOrder PseudoOrderedRing ConstructiveOrderedField CompleteField.
Local Open Scope hierarchy_scope.

(** * 1. The partial order *)

(** Over any strict order on a set. *)
Section LtOrEqPartialOrder.

  Context {A : Type} `{IsHSet A} `{Lt A} `{!IsStrictOrder A}.

  Lemma ishprop_lt_or_eq_pseudo (x y : A) : IsHProp (lt_or_eq x y).
  Proof.
    apply ishprop_sum; [exact _ | exact _ |].
    intros l e. destruct e. exact (irreflexivity x l).
  Qed.

  Definition ispartialorder_lt_or_eq : @IsPartialOrder A lt_or_eq.
  Proof.
    snapply Build_IsPartialOrder; [snapply Build_IsPreOrder |].
    - exact ishprop_lt_or_eq_pseudo.
    - intro x. exact (inr idpath).
    - intros x y z [l | e] [m | f].
      + exact (inl (transitivity l m)).
      + destruct f. exact (inl l).
      + destruct e. exact (inl m).
      + destruct e, f. exact (inr idpath).
    - intros x y [l | e] [m | f].
      + elim (irreflexivity x (transitivity l m)).
      + exact f^.
      + exact e.
      + exact e.
  Defined. (* data: an instance whose fields are computed with *)

End LtOrEqPartialOrder.

(** * 2. The ordered ring and the strictly ordered ring *)

Section LtOrEqOrderedRing.

  Context {A : Type} `{IsConstructiveOrderedField A}.

  Definition isorderedring_lt_or_eq : @IsOrderedRing A _ _ _ _ _ lt_or_eq.
  Proof.
    snapply Build_IsOrderedRing.
    - exact _.
    - exact ispartialorder_lt_or_eq.
    - intros x y z [l | e].
      + exact (inl (pseudo_ordered_ring_plus_lt_l x y z l)).
      + exact (inr (ap (plus x) e)).
    - exact (inl cof_zero_lt_one).
    - intros x y [l | e] [m | f].
      + exact (inl (pseudo_ordered_ring_mult_pos x y l m)).
      + destruct f. exact (inr (ring_mult_0_r x)^).
      + destruct e. exact (inr (ring_mult_0_l y)^).
      + destruct e. exact (inr (ring_mult_0_l y)^).
  Defined. (* data: an instance whose fields are computed with *)

  Definition isstrictorderedring_lt_or_eq : @IsStrictOrderedRing A _ _ _ _ _ lt_or_eq _.
  Proof.
    snapply Build_IsStrictOrderedRing.
    - exact isorderedring_lt_or_eq.
    - exact _.
    - intros x y. split.
      + intro l. refine (inl l, _). intros [m | e].
        * exact (irreflexivity x (transitivity l m)).
        * destruct e. exact (irreflexivity y l).
      + intros [[l | e] n]; [exact l |]. elim (n (inr e^)).
    - exact cof_zero_lt_one.
    - exact pseudo_mult_lt_l.
    - exact pseudo_mult_lt_r.
  Defined. (* data: an instance whose fields are computed with *)

End LtOrEqOrderedRing.

(** "[<] or [=]" is reflexive by its second case. *)
Example lt_or_eq_refl_example {A : Type} `{IsConstructiveOrderedField A} (x : A)
  : lt_or_eq x x := inr idpath.
