(** The two order facts behind the approximate intermediate value
    theorem. First a discrete one: values [v 0], ..., [v n] in a
    pseudo-ordered ring that start below [η > 0], end above [0], and
    rise by less than [η] at each step merely have one strictly between
    [- η] and [η]. The proof walks the values once, choosing at each
    by cotransitivity of [0 < η] whether [v (i + 1)] is positive (then
    [v i] is the answer) or below [η] (then walk on), so no choice
    beyond a finite walk is used. Second, in a lattice-ordered
    pseudo-ordered ring, translation by [c ≥ 0] moves a meet by at most
    [c]: [(x + c) ⊓ b ≤ x ⊓ b + c], and a meet with a fixed element is
    monotone. These bound the steps of the partition [(a + i δ) ⊓ b] of
    ApproxIVT.v.

    Original. HoTT Book (first edition, current online build) Exercise
    11.13, page 424, whose hint is to use a finite partition rather
    than bisection.

    Contents:
    1. The discrete step
    2. Differences under addition
    3. Meets under translation

    Layer: Numbers.
    Dependencies: Hierarchy Operations, Notations, Orders, Apartness,
    Monoid, Ring, ApartRing, PseudoOrder, PseudoOrderedRing,
    LatticeOfOrder; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring ApartRing
  PseudoOrder PseudoOrderedRing LatticeOfOrder.
Local Open Scope hierarchy_scope.

Section Steps.

  Context {A : Type} `{IsPseudoOrderedRing A}.

  Lemma pseudo_lt_plus_pos (x c : A) (p : 0 < c) : x < x + c.
  Proof.
    refine (transport (fun w => w < x + c) (monoid_unit_r (op := plus) x) _).
    exact (pseudo_ordered_ring_plus_lt_l x 0 c p).
  Qed.

  (** * 1. The discrete step *)

  Lemma approx_zero_steps (η : A) (hη : 0 < η) (n : nat)
    : forall v : nat -> A, v O < η -> 0 < v n -> (forall i, v (S i) < v i + η) ->
      merely { i : nat & prod (v i < η) (0 < v i + η) }.
  Proof.
    induction n as [| n IH]; intros v h0 hn hs.
    - exact (tr (O; (h0, transitivity hn (pseudo_lt_plus_pos _ _ hη)))).
    - refine (Trunc_rec _ (pseudo_order_cotrans 0 η hη (v (S O)))). intros [p | p].
      + exact (tr (O; (h0, transitivity p (hs O)))).
      + refine (Trunc_functor (-1) _ (IH (fun i => v (S i)) p hn (fun i => hs (S i)))).
        intros [i q]. exact (S i; q).
  Qed.

  (** * 2. Differences under addition *)

  Lemma plus_neg_cancel_r (y c : A) : y + c + - c = y.
  Proof.
    refine ((sg_assoc (op := plus) _ _ _)^ @ _).
    refine (ap (plus y) (group_inv_r (op := plus) (unit := zero) c) @ _).
    exact (monoid_unit_r (op := plus) y).
  Qed.

  Lemma neg_plus_cancel_r (y c : A) : y + - c + c = y.
  Proof.
    refine ((sg_assoc (op := plus) _ _ _)^ @ _).
    refine (ap (plus y) (group_inv_l (op := plus) (unit := zero) c) @ _).
    exact (monoid_unit_r (op := plus) y).
  Qed.

  Lemma pseudo_plus_le_r (x y z : A) (p : x ≤ y) : x + z ≤ y + z.
  Proof.
    refine (transport (fun w => w ≤ y + z) (abgroup_comm z x) _).
    refine (transport (fun w => z + x ≤ w) (abgroup_comm z y) _).
    exact (pseudo_plus_le_l z x y p).
  Qed.

  Lemma pseudo_sub_le_self (x c : A) (p : 0 ≤ c) : x - c ≤ x.
  Proof.
    refine (transport (fun w => x - c ≤ w) (neg_plus_cancel_r x c) _).
    refine (transport (fun w => w ≤ x - c + c) (monoid_unit_r (op := plus) (x - c)) _).
    exact (pseudo_plus_le_l (x - c) 0 c p).
  Qed.

  (** * 3. Meets under translation *)

  Context `{Meet A, Join A} `{!IsLatticeOrder A}.

  Lemma meet_plus_le (x c b : A) (p : 0 ≤ c) : (x + c) ⊓ b ≤ x ⊓ b + c.
  Proof.
    set (m := (x + c) ⊓ b).
    refine (transport (fun w => w ≤ _) (neg_plus_cancel_r m c) (pseudo_plus_le_r _ _ c _)).
    apply meet_glb.
    - refine (transport (fun w => m - c ≤ w) (plus_neg_cancel_r x c) _).
      exact (pseudo_plus_le_r _ _ (- c) (meet_lb_l (x + c) b)).
    - exact (transitivity (pseudo_sub_le_self m c p) (meet_lb_r (x + c) b)).
  Qed.

  Lemma meet_le_mono (x y b : A) (p : x ≤ y) : x ⊓ b ≤ y ⊓ b.
  Proof.
    apply meet_glb.
    - exact (transitivity (meet_lb_l x b) p).
    - exact (meet_lb_r x b).
  Qed.

End Steps.
