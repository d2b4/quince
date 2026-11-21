(** Squares and differences in ordered rings and ordered fields: the
    sign of a difference, multiplication by a non-negative element is
    monotone, as is the product of two non-negative increasing pairs
    and so squaring on the non-negative elements, a sum of two non-negative elements vanishes only when both do; in
    an ordered field a square is non-negative, vanishes only at zero,
    and a non-negative element bounds every element whose square its
    square bounds, so non-negative square roots are unique;
    multiplication by a positive element reflects non-negativity and
    positivity, and a negative product with a negative factor has a
    positive other factor; an inequality may be multiplied through by a
    positive element ([div_le_of_le_mult], [le_mult_of_div_le],
    [le_div_of_mult], gathered here on 2026-11-07, known defect S27-3). The
    inner products of section 11 use these for Cauchy-Schwarz and the
    Euclidean norm.

    Original. The statement list is Mathlib's (at 56a00585):
    [sub_nonneg] from Algebra.Order.Group.Unbundled.Basic,
    [add_eq_zero_iff_of_nonneg] from Algebra.Order.Monoid.Unbundled.Basic,
    [mul_le_mul_of_nonneg_left] and [mul_le_mul] from
    Algebra.Order.GroupWithZero.Defs, [mul_self_le_mul_self] and
    [pos_of_mul_pos_right] from Algebra.Order.GroupWithZero.Basic,
    [mul_self_eq_zero] from Algebra.GroupWithZero.Defs,
    [abs_le_of_sq_le_sq] from Algebra.Order.Ring.Abs (here [a ≤ b], not
    [|a| ≤ b]), and [mul_self_nonneg], [mul_self_inj],
    [nonneg_of_mul_nonneg_right] and [pos_of_mul_neg_right] (here with
    [a < 0] for [a ≤ 0]) from Algebra.Order.Ring.Unbundled.Basic; the
    proofs use only the fields of Hierarchy/OrderedRing and the lemmas
    of Hierarchy/OrderedField. No type in this
    layer carries an ordered ring, so the lemmas have no example here;
    LinearAlgebra/EuclideanNorm.v applies them.

    Contents:
    1. Ordered rings: differences, monotone multiplication, vanishing sums
    2. Ordered fields: squares, multiplying through by a positive element

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField.
Local Open Scope hierarchy_scope.

(** * 1. Ordered rings *)

Section OrderedRingSquares.

  Context {A : Type} `{IsOrderedRing A}.

  Lemma sub_nonneg_of_le (x y : A) (p : x ≤ y) : 0 ≤ y - x.
  Proof.
    refine (transport (fun w => w ≤ _) (group_inv_r (op := plus) (unit := zero) x) _).
    exact (ordered_ring_plus_le_r x y (- x) p).
  Qed.

  Lemma le_of_sub_nonneg (x y : A) (p : 0 ≤ y - x) : x ≤ y.
  Proof.
    pose proof (ordered_ring_plus_le_r _ _ x p) as q.
    refine (transport (fun w => w ≤ _) (monoid_unit_l (op := plus) (unit := zero) x) _).
    refine (transport (fun w => _ ≤ w) _ q).
    refine ((sg_assoc (op := plus) y (- x) x)^ @ _).
    refine (ap (plus y) (group_inv_l (op := plus) (unit := zero) x) @ _).
    exact (monoid_unit_r (op := plus) (unit := zero) y).
  Qed.

  Lemma mult_le_l (c x y : A) (hc : 0 ≤ c) (p : x ≤ y) : c * x ≤ c * y.
  Proof.
    apply le_of_sub_nonneg.
    refine (transport (fun w => 0 ≤ w) _ (ordered_ring_mult_nonneg c _ hc (sub_nonneg_of_le x y p))).
    exact (ring_distr_l c y (- x) @ ap (plus (c * y)) (ring_neg_mult_r c x)).
  Qed.

  Lemma mult_le_r (c x y : A) (hc : 0 ≤ c) (p : x ≤ y) : x * c ≤ y * c.
  Proof.
    apply le_of_sub_nonneg.
    refine (transport (fun w => 0 ≤ w) _ (ordered_ring_mult_nonneg _ c (sub_nonneg_of_le x y p) hc)).
    exact (ring_distr_r y (- x) c @ ap (plus (y * c)) (ring_neg_mult_l x c)).
  Qed.

  (** Products of two nonnegative increasing pairs. *)
  Lemma mult_le_both (a b c d : A) (ha : 0 ≤ a) (hc : 0 ≤ c) (ab : a ≤ b) (cd : c ≤ d)
    : a * c ≤ b * d.
  Proof. exact (transitivity (mult_le_r c a b hc ab) (mult_le_l b c d (transitivity ha ab) cd)). Qed.

  (** Squaring is monotone on the non-negative elements. *)
  Lemma square_le (a b : A) (ha : 0 ≤ a) (p : a ≤ b) : a * a ≤ b * b.
  Proof. exact (mult_le_both a b a b ha ha p p). Qed.

  (** Two non-negative elements with sum zero are zero. *)
  Lemma nonneg_plus_zero_l (x y : A) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x + y = 0) : x = 0.
  Proof.
    apply (antisymmetry le); [| exact hx].
    refine (transport (fun w => w ≤ 0) (monoid_unit_r (op := plus) (unit := zero) x) _).
    exact (transport (fun w => _ ≤ w) e (ordered_ring_plus_le_l x 0 y hy)).
  Qed.

  Lemma nonneg_plus_zero_r (x y : A) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x + y = 0) : y = 0.
  Proof.
    exact (nonneg_plus_zero_l y x hy hx (abgroup_comm (op := plus) y x @ e)).
  Qed.

End OrderedRingSquares.

(** * 2. Ordered fields *)

Section OrderedFieldSquares.

  Context {A : Type} `{IsOrderedField A}.

  Lemma neg_mult_neg (x : A) : (- x) * (- x) = x * x.
  Proof.
    exact (ring_neg_mult_l x (- x) @ ap neg (ring_neg_mult_r x x) @ ring_neg_neg (x * x)).
  Qed.

  Lemma square_nonneg (x : A) : 0 ≤ x * x.
  Proof.
    destruct (ordered_field_trichotomy 0 x) as [[l | e] | g].
    - exact (mult_pos_nonneg x x l (strict_ordered_ring_lt_le 0 x l)).
    - destruct e. exact (transport (fun w => 0 ≤ w) (ring_mult_0_l 0)^ (reflexivity 0)).
    - pose proof (neg_pos_of_neg x g) as l.
      exact (transport (fun w => 0 ≤ w) (neg_mult_neg x)
               (mult_pos_nonneg _ _ l (strict_ordered_ring_lt_le 0 _ l))).
  Qed.

  Lemma square_zero (x : A) (e : x * x = 0) : x = 0.
  Proof.
    destruct (ordered_field_trichotomy 0 x) as [[l | e'] | g].
    - elim (ne_of_lt 0 (x * x) (strict_ordered_ring_mult_pos x x l l) e^).
    - exact e'^.
    - pose proof (neg_pos_of_neg x g) as l.
      elim (ne_of_lt 0 _ (strict_ordered_ring_mult_pos _ _ l l) (neg_mult_neg x @ e)^).
  Qed.

  (** A non-negative [b] bounds every [a] with [a a ≤ b b]. *)
  Lemma le_of_square_le (a b : A) (hb : 0 ≤ b) (p : a * a ≤ b * b) : a ≤ b.
  Proof.
    destruct (ordered_field_trichotomy a b) as [[l | e] | g].
    - exact (strict_ordered_ring_lt_le a b l).
    - destruct e. exact (reflexivity a).
    - pose proof (le_lt_trans 0 b a hb g) as ha.
      refine (Empty_rec (strict_ordered_ring_lt_not_le (b * b) (a * a) _ p)).
      exact (le_lt_trans _ (b * a) _ (mult_le_l b b a hb (strict_ordered_ring_lt_le b a g))
               (strict_ordered_ring_mult_lt_r a b a ha g)).
  Qed.

  (** Multiplying by a positive element reflects non-negativity. *)
  Lemma nonneg_of_mult_pos_l (a x : A) (ha : 0 < a) (p : 0 ≤ a * x) : 0 ≤ x.
  Proof.
    pose proof (mult_le_l (/ a) 0 (a * x) (strict_ordered_ring_lt_le 0 _ (inv_pos a ha)) p) as q.
    refine (transport (fun w => w ≤ x) (ring_mult_0_r (/ a)) (transport (fun w => _ ≤ w) _ q)).
    refine (sg_assoc (op := mult) _ _ _ @ _).
    refine (ap (fun w => w * x) (cring_mult_comm (/ a) a @ decfield_mult_inv a _) @ _).
    - exact (fun e => ne_of_lt 0 a ha e^).
    - exact (monoid_unit_l (op := mult) x).
  Qed.

  (** Multiplying by a positive element reflects positivity. *)
  Lemma pos_of_mult_pos_l (a x : A) (ha : 0 < a) (p : 0 < a * x) : 0 < x.
  Proof.
    refine (transport (fun w => 0 < w) _ (strict_ordered_ring_mult_pos (/ a) (a * x) (inv_pos a ha) p)).
    refine (sg_assoc (op := mult) _ _ _ @ _).
    refine (ap (fun w => w * x) (cring_mult_comm (/ a) a @ decfield_mult_inv a _) @ _).
    - exact (fun e => ne_of_lt 0 a ha e^).
    - exact (monoid_unit_l (op := mult) x).
  Qed.

  (** A negative product with a negative element has a positive factor. *)
  Lemma pos_of_mult_neg_l (a x : A) (ha : a < 0) (p : a * x < 0) : 0 < x.
  Proof.
    refine (pos_of_mult_pos_l (- a) x (neg_pos_of_neg a ha) _).
    exact (transport (fun w => 0 < w) (ring_neg_mult_l a x)^ (neg_pos_of_neg _ p)).
  Qed.

  (** A non-negative square root is unique. *)
  Lemma square_inj_nonneg (x y : A) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x * x = y * y) : x = y.
  Proof.
    apply (antisymmetry le).
    - exact (le_of_square_le x y hy (transport (fun w => _ ≤ w) e (reflexivity _))).
    - exact (le_of_square_le y x hx (transport (fun w => _ ≤ w) e^ (reflexivity _))).
  Qed.

  Lemma div_le_of_le_mult (q c s : A) (hs : 0 < s) (h : q ≤ c * s) : q / s ≤ c.
  Proof.
    pose proof (mult_le_r (/ s) _ _ (strict_ordered_ring_lt_le _ _ (inv_pos s hs)) h) as h1.
    refine (transport (fun w => _ ≤ w) _ h1).
    refine ((sg_assoc (op := mult) c s (/ s))^ @ _).
    exact (ap (mult c) (decfield_mult_inv s (fun z => ne_of_lt _ _ hs z^))
           @ monoid_unit_r (op := mult) c).
  Qed.

  Lemma le_mult_of_div_le (q c s : A) (hs : 0 < s) (h : q / s ≤ c) : q ≤ c * s.
  Proof.
    pose proof (mult_le_r s _ _ (strict_ordered_ring_lt_le _ _ hs) h) as h1.
    refine (transport (fun w => w ≤ _) _ h1).
    refine ((sg_assoc (op := mult) q (/ s) s)^ @ _).
    exact (ap (mult q) (cring_mult_comm (/ s) s @ decfield_mult_inv s (fun z => ne_of_lt _ _ hs z^))
           @ monoid_unit_r (op := mult) q).
  Qed.

  Lemma le_div_of_mult (x y a : A) (ha : 0 < a) (h : a * x ≤ y) : x ≤ y / a.
  Proof.
    pose proof (mult_le_r (/ a) _ _ (strict_ordered_ring_lt_le _ _ (inv_pos a ha)) h) as h1.
    refine (transport (fun w => w ≤ _) _ h1).
    refine (ap (fun w => w * / a) (cring_mult_comm a x) @ (sg_assoc (op := mult) x a (/ a))^ @ _).
    exact (ap (mult x) (decfield_mult_inv a (fun z => ne_of_lt _ _ ha z^))
           @ monoid_unit_r (op := mult) x).
  Qed.

End OrderedFieldSquares.
