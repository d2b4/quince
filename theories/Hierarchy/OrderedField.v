(** Lemmas on strictly ordered rings and ordered fields that the maps
    of the integers and the rationals into them use: mixed strict and
    non-strict transitivity, the positivity of [of_nat (S n)], the sign
    of a difference, sums of positive and non-negative elements, the
    inverse of a positive element, and the decisions of paths and of
    [≤] against [<] that trichotomy gives.

    Original. The statement list is Mathlib's (at the commit the
    ledger pins) Order.Defs.PartialOrder ([lt_of_lt_of_le],
    [lt_of_le_of_lt]), Data.Nat.Cast.Order.Ring ([Nat.cast_nonneg]),
    Data.Nat.Cast.Order.Basic ([Nat.cast_add_one_pos]),
    Algebra.Order.Group.Unbundled.Basic ([sub_pos], the additive form
    of [one_lt_div']) and Algebra.Order.GroupWithZero.Basic
    ([inv_pos]). Mathlib's [sub_pos] and [inv_pos] are equivalences:
    here [sub_pos] is the two implications [lt_of_sub_pos] and
    [sub_pos_of_lt], and [inv_pos] the forward one only. The proofs use
    only the fields of Hierarchy/OrderedRing. No type in this layer carries an
    ordered field, so the examples of [ordered_field_decidable_paths]
    and [le_lt_dec] are in Numbers/OfQOrder.v, at [Q].

    Contents:
    1. Strictly ordered rings: mixed transitivity, [of_nat], differences,
       negation and sums of positive and non-negative elements
    2. Ordered fields: decidable paths, [≤] against [<], the inverse of
       a positive element

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing.
Local Open Scope hierarchy_scope.

(** * 1. Strictly ordered rings *)

Section OrderedRingLemmas.

  Context {A : Type} `{IsOrderedRing A}.

  Lemma of_nat_nonneg (n : nat) : (0 : A) ≤ of_nat n.
  Proof.
    induction n as [| n IH].
    - exact (reflexivity _).
    - exact (ordered_ring_plus_nonneg 1 _ ordered_ring_zero_le_one IH).
  Qed.

End OrderedRingLemmas.

Section StrictOrderedRingLemmas.

  Context {A : Type} `{IsStrictOrderedRing A}.

  Lemma lt_le_trans (x y z : A) (p : x < y) (q : y ≤ z) : x < z.
  Proof.
    apply (snd (strict_ordered_ring_lt_iff _ _)). split.
    - exact (transitivity (strict_ordered_ring_lt_le x y p) q).
    - intro r. exact (strict_ordered_ring_lt_not_le x y p (transitivity q r)).
  Qed.

  Lemma le_lt_trans (x y z : A) (p : x ≤ y) (q : y < z) : x < z.
  Proof.
    apply (snd (strict_ordered_ring_lt_iff _ _)). split.
    - exact (transitivity p (strict_ordered_ring_lt_le y z q)).
    - intro r. exact (strict_ordered_ring_lt_not_le y z q (transitivity r p)).
  Qed.

  Lemma of_nat_pos (n : nat) : (0 : A) < of_nat (S n).
  Proof.
    refine (lt_le_trans 0 1 _ strict_ordered_ring_zero_lt_one _).
    refine (transport (fun w => w ≤ _) (monoid_unit_r (op := plus) (unit := zero) 1) _).
    exact (ordered_ring_plus_le_l 1 0 _ (of_nat_nonneg n)).
  Qed.

  (** The sign of a difference. *)
  Lemma lt_of_sub_pos (x y : A) (p : 0 < y - x) : x < y.
  Proof.
    pose proof (strict_ordered_ring_plus_lt_r _ _ x p) as q.
    refine (transport (fun w => w < _) (monoid_unit_l (op := plus) (unit := zero) x) _).
    refine (transport (fun w => _ < w) _ q).
    refine ((sg_assoc (op := plus) y (- x) x)^ @ _).
    refine (ap (plus y) (group_inv_l (op := plus) (unit := zero) x) @ _).
    exact (monoid_unit_r (op := plus) (unit := zero) y).
  Qed.

  Lemma sub_pos_of_lt (x y : A) (p : x < y) : 0 < y - x.
  Proof.
    refine (transport (fun w => w < _) (group_inv_r (op := plus) (unit := zero) x) _).
    exact (strict_ordered_ring_plus_lt_r x y (- x) p).
  Qed.

  Definition ne_of_lt (x y : A) (p : x < y) : x <> y
    := fun e => irreflexivity x (transport (fun w => x < w) e^ p).

  Lemma neg_pos_of_neg (x : A) (p : x < 0) : 0 < - x.
  Proof.
    pose proof (strict_ordered_ring_plus_lt_r x 0 (- x) p) as q.
    rewrite (group_inv_r (op := plus) (unit := zero) x),
      (monoid_unit_l (op := plus) (unit := zero) (- x)) in q.
    exact q.
  Qed.

  (** Sums of a positive and a non-negative element. *)
  Lemma plus_pos_nonneg (x y : A) (p : 0 < x) (q : 0 ≤ y) : 0 < x + y.
  Proof.
    refine (lt_le_trans _ (x + 0) _ _ (ordered_ring_plus_le_l x 0 y q)).
    exact (transport (fun w => 0 < w) (monoid_unit_r (op := plus) (unit := zero) x)^ p).
  Qed.

  Lemma plus_nonneg_pos (x y : A) (p : 0 ≤ x) (q : 0 < y) : 0 < x + y.
  Proof.
    exact (transport (fun w => 0 < w) (abgroup_comm (op := plus) y x) (plus_pos_nonneg y x q p)).
  Qed.

  Lemma mult_pos_nonneg (x y : A) (p : 0 < x) (q : 0 ≤ y) : 0 ≤ x * y.
  Proof. exact (ordered_ring_mult_nonneg x y (strict_ordered_ring_lt_le 0 x p) q). Qed.

End StrictOrderedRingLemmas.

(** * 2. Ordered fields *)

Section OrderedFieldLemmas.

  Context {A : Type} `{IsOrderedField A}.

  (** Trichotomy decides paths. A definition rather than an instance,
      so that types with their own decision procedure keep it. *)
  Definition ordered_field_decidable_paths : DecidablePaths A.
  Proof.
    intros x y. destruct (ordered_field_trichotomy x y) as [[l | e] | g].
    - right. exact (ne_of_lt x y l).
    - left. exact e.
    - right. intro e. exact (ne_of_lt y x g e^).
  Defined. (* data: its value is computed with *)

  (** Trichotomy decides [x ≤ y] against [y < x]. *)
  Definition le_lt_dec (x y : A) : (x ≤ y) + (y < x).
  Proof.
    destruct (ordered_field_trichotomy x y) as [[l | e] | g].
    - exact (inl (strict_ordered_ring_lt_le x y l)).
    - exact (inl (transport (fun w => x ≤ w) e (reflexivity x))).
    - exact (inr g).
  Defined. (* data: its value is computed with *)

  Lemma inv_pos (x : A) (p : 0 < x) : 0 < / x.
  Proof.
    pose proof (decfield_mult_inv x (fun e => ne_of_lt 0 x p e^)) as i.
    destruct (ordered_field_trichotomy 0 (/ x)) as [[l | e] | g].
    - exact l.
    - refine (Empty_rec (decfield_nontrivial _)).
      exact (i^ @ ap (mult x) e^ @ ring_mult_0_r x).
    - pose proof (strict_ordered_ring_mult_lt_l x _ _ p g) as q.
      rewrite i, ring_mult_0_r in q.
      exact (Empty_rec (irreflexivity 0
               (transitivity strict_ordered_ring_zero_lt_one q))).
  Qed.

End OrderedFieldLemmas.
