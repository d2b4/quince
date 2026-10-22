(** Minimum and maximum of rationals, which are [dec_min] and
    [dec_max] of [Hierarchy/DecidablePseudoOrder] at [Q] and make [Q] a
    lattice order and so a lattice, and the mixed strict and non-strict
    order lemmas that interval arithmetic on the rationals uses:
    decision of [≤] against [<], transitivity through either,
    rewriting, and multiplication by a factor of known sign. Those that
    [Hierarchy/OrderedRing], [OrderedField] and [OrderedSquares] prove
    for every ordered field are those lemmas at [Q], and the
    non-strict bounds of the minimum and maximum, their commutativity
    and their values when the order of the arguments is known, are the
    lattice-order laws of [Hierarchy/LatticeOfOrder] at [Q]. Linear facts about sums,
    differences and negation have no lemma here: [linarith]
    ([Numbers/Linarith]) proves each where it is used.

    Original; the statement names follow Rocq Stdlib's QArith and
    RIneq where a name exists there; nothing is copied.

    Contents:
    1. Mixed transitivity, decision and rewriting
    2. Products by a factor of known sign
    3. [Q_min] and [Q_max]

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing,
    RationalsOrderedField, RationalsTactic, Linarith, Hierarchy
    Operations, Notations, Orders, OrderedRing, OrderedField,
    OrderedSquares, Lattice, LatticeOfOrder, DecidablePseudoOrder; HoTT
    Basics, Types;
    Stdlib Setoid, Morphisms, Ring.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing OrderedField
  OrderedSquares Lattice LatticeOfOrder DecidablePseudoOrder.
From Quince.Numbers Require Import Rationals RationalsRing
 RationalsOrderedField RationalsTactic Linarith.
From Stdlib Require Import Setoid Morphisms Ring.
Local Open Scope hierarchy_scope.

(** * 1. Mixed transitivity, decision and rewriting *)

Lemma Q_lt_le (x y : Q) : x < y -> x ≤ y.
Proof. exact (strict_ordered_ring_lt_le x y). Qed.

Lemma Q_lt_not_le (x y : Q) : x < y -> y ≤ x -> Empty.
Proof. intros p q. exact (snd (fst (Q_lt_iff x y) p) q). Qed.

Definition Q_le_lt_dec (x y : Q) : (x ≤ y) + (y < x) := le_lt_dec x y.

Lemma Q_lt_le_trans (x y z : Q) : x < y -> y ≤ z -> x < z.
Proof. exact (lt_le_trans x y z). Qed.

Lemma Q_le_lt_trans (x y z : Q) : x ≤ y -> y < z -> x < z.
Proof. exact (le_lt_trans x y z). Qed.

Lemma Q_lt_rewrite_l {x x' y : Q} : x = x' -> x < y -> x' < y.
Proof. intros []. exact idmap. Qed.

Lemma Q_lt_rewrite_r {x y y' : Q} : y = y' -> x < y -> x < y'.
Proof. intros []. exact idmap. Qed.

(** * 2. Products by a factor of known sign *)

Lemma Q_mult_le_l (x y z : Q) : 0 ≤ x -> y ≤ z -> x * y ≤ x * z.
Proof. exact (mult_le_l x y z). Qed.

Lemma Q_mult_le_r (x y z : Q) : 0 ≤ x -> y ≤ z -> y * x ≤ z * x.
Proof. exact (mult_le_r x y z). Qed.

Lemma Q_mult_le_l_nonpos (x y z : Q) : x ≤ 0 -> y ≤ z -> x * z ≤ x * y.
Proof.
  intros px p. pose proof (Q_mult_le_l (- x) y z ltac:(linarith) p) as h.
  assert (ey : - x * y = - (x * y)) by q_ring. assert (ez : - x * z = - (x * z)) by q_ring.
  rewrite ey, ez in h. linarith.
Qed.

Lemma Q_mult_le_r_nonpos (x y z : Q) : x ≤ 0 -> y ≤ z -> z * x ≤ y * x.
Proof.
  intros px p. rewrite (Q_mult_comm z x), (Q_mult_comm y x). exact (Q_mult_le_l_nonpos x y z px p).
Qed.

Definition Q_pos_ne_zero (x : Q) (p : 0 < x) : x <> 0 := fun e => ne_of_lt 0 x p e^.

Lemma Q_inv_pos (x : Q) : 0 < x -> 0 < / x.
Proof. exact (inv_pos x). Qed.

(** * 3. [Q_min] and [Q_max] *)

(** [Hierarchy/DecidablePseudoOrder]'s [dec_min] and [dec_max] at [Q],
    which make [Q] a lattice order and so a lattice. *)

Definition Q_min (a b : Q) : Q := dec_min a b.
Definition Q_max (a b : Q) : Q := dec_max a b.

#[export] Instance Q_meet : Meet Q := Q_min.
#[export] Instance Q_join : Join Q := Q_max.

#[export] Instance Q_islatticeorder : IsLatticeOrder Q := islatticeorder_decidable.

#[export] Instance Q_islattice : IsLattice Q := islattice_latticeorder.

Lemma Q_min_case (P : Q -> Type) (a b : Q) : P a -> P b -> P (Q_min a b).
Proof.
  intros pa pb. unfold Q_min, dec_min. destruct (ordered_field_trichotomy a b); assumption.
Qed.

Lemma Q_max_case (P : Q -> Type) (a b : Q) : P a -> P b -> P (Q_max a b).
Proof.
  intros pa pb. unfold Q_max, dec_max. destruct (ordered_field_trichotomy a b); assumption.
Qed.

Lemma Q_min_le_l (a b : Q) : Q_min a b ≤ a.
Proof. exact (meet_lb_l a b). Qed.

Lemma Q_min_le_r (a b : Q) : Q_min a b ≤ b.
Proof. exact (meet_lb_r a b). Qed.

Lemma Q_le_max_l (a b : Q) : a ≤ Q_max a b.
Proof. exact (join_ub_l a b). Qed.

Lemma Q_le_max_r (a b : Q) : b ≤ Q_max a b.
Proof. exact (join_ub_r a b). Qed.

Lemma Q_lt_min (q a b : Q) : q < a -> q < b -> q < Q_min a b.
Proof. exact (Q_min_case (fun w => q < w) a b). Qed.

Lemma Q_max_lt (q a b : Q) : a < q -> b < q -> Q_max a b < q.
Proof. exact (Q_max_case (fun w => w < q) a b). Qed.

Lemma Q_min_comm (a b : Q) : Q_min a b = Q_min b a.
Proof. exact (@lo_meet_comm Q _ _ _ Q_islatticeorder a b). Qed.

Lemma Q_max_comm (a b : Q) : Q_max a b = Q_max b a.
Proof. exact (@lo_join_comm Q _ _ _ Q_islatticeorder a b). Qed.

(** The value of each when the order of its arguments is known. *)
Lemma Q_min_eq_l (a b : Q) : a ≤ b -> Q_min a b = a.
Proof. exact (fst (@lo_le_iff_meet Q _ _ _ Q_islatticeorder a b)). Qed.

Lemma Q_min_eq_r (a b : Q) : b ≤ a -> Q_min a b = b.
Proof.
  intro h. exact (Q_min_comm a b @ Q_min_eq_l b a h).
Qed.

Lemma Q_max_eq_r (a b : Q) : a ≤ b -> Q_max a b = b.
Proof. exact (fst (@lo_le_iff_join Q _ _ _ Q_islatticeorder a b)). Qed.

Lemma Q_max_eq_l (a b : Q) : b ≤ a -> Q_max a b = a.
Proof.
  intro h. exact (Q_max_comm a b @ Q_max_eq_r b a h).
Qed.

Example Q_min_example : Q_min 0 1 = 0 := dec_min_lt 0 1 strict_ordered_ring_zero_lt_one.
Example Q_max_example : Q_max 0 1 = 1 := dec_max_lt 0 1 strict_ordered_ring_zero_lt_one.
