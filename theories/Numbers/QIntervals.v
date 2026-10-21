(** Products over rational intervals: for [s] in [a, b] and [t] in
    [c, d], the product [s * t] lies above one of the four corner
    products [a c], [a d], [b c], [b d] and below one of them; a product
    of two quantities bounded by [w] and [M] in absolute value is at
    most [w M]; and two products of points of the same box differ by at
    most the widths of the box weighted by bounds on the other factor.
    These are what multiplication of Dedekind cuts needs.

    Original; nothing is copied.

    Contents:
    1. A product lies between corner products
    2. Bounded factors
    3. Differences of products over a box

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, Linarith, Hierarchy Operations, Notations, OrderedRing; HoTT
    Basics, Types; Stdlib Setoid, Morphisms, Ring.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Linarith.
From Stdlib Require Import Setoid Morphisms Ring.
Local Open Scope hierarchy_scope.

(** * 1. A product lies between corner products *)

  Lemma corner_below (a b c d s t : Q) (ha : a ≤ s) (hb : s ≤ b) (hc : c ≤ t) (hd : t ≤ d)
    : ((a * c ≤ s * t) + (a * d ≤ s * t)) + ((b * c ≤ s * t) + (b * d ≤ s * t)).
  Proof.
    destruct (Q_le_lt_dec 0 t) as [t0 | tn].
    - pose proof (Q_mult_le_r t a s t0 ha) as h.
      destruct (Q_le_lt_dec 0 a) as [a0 | an].
      + left; left. exact (Q_le_trans _ _ _ (Q_mult_le_l a c t a0 hc) h).
      + left; right. exact (Q_le_trans _ _ _ (Q_mult_le_l_nonpos a t d (Q_lt_le _ _ an) hd) h).
    - pose proof (Q_mult_le_r_nonpos t s b (Q_lt_le _ _ tn) hb) as h.
      destruct (Q_le_lt_dec 0 b) as [b0 | bn].
      + right; left. exact (Q_le_trans _ _ _ (Q_mult_le_l b c t b0 hc) h).
      + right; right. exact (Q_le_trans _ _ _ (Q_mult_le_l_nonpos b t d (Q_lt_le _ _ bn) hd) h).
  Qed.

  Lemma corner_above (a b c d s t : Q) (ha : a ≤ s) (hb : s ≤ b) (hc : c ≤ t) (hd : t ≤ d)
    : ((s * t ≤ a * c) + (s * t ≤ a * d)) + ((s * t ≤ b * c) + (s * t ≤ b * d)).
  Proof.
    destruct (Q_le_lt_dec 0 t) as [t0 | tn].
    - pose proof (Q_mult_le_r t s b t0 hb) as h.
      destruct (Q_le_lt_dec 0 b) as [b0 | bn].
      + right; right. exact (Q_le_trans _ _ _ h (Q_mult_le_l b t d b0 hd)).
      + right; left. exact (Q_le_trans _ _ _ h (Q_mult_le_l_nonpos b c t (Q_lt_le _ _ bn) hc)).
    - pose proof (Q_mult_le_r_nonpos t a s (Q_lt_le _ _ tn) ha) as h.
      destruct (Q_le_lt_dec 0 a) as [a0 | an].
      + left; right. exact (Q_le_trans _ _ _ h (Q_mult_le_l a t d a0 hd)).
      + left; left. exact (Q_le_trans _ _ _ h (Q_mult_le_l_nonpos a c t (Q_lt_le _ _ an) hc)).
  Qed.

(** * 2. Bounded factors *)

Lemma prod_bound (u t w M : Q) : - w ≤ u -> u ≤ w -> - M ≤ t -> t ≤ M -> u * t ≤ w * M.
Proof.
  intros p1 p2 p3 p4.
  assert (w0 : 0 ≤ w) by linarith. assert (M0 : 0 ≤ M) by linarith.
  pose proof (ordered_ring_mult_nonneg w M w0 M0) as wM.
  destruct (Q_le_lt_dec 0 u) as [u0 | un], (Q_le_lt_dec 0 t) as [t0 | tn].
  - exact (Q_le_trans _ _ _ (Q_mult_le_l u t M u0 p4) (Q_mult_le_r M u w M0 p2)).
  - pose proof (Q_mult_le_l u t 0 u0 (Q_lt_le _ _ tn)) as h.
    assert (e : u * 0 = 0) by q_ring. rewrite e in h. linarith.
  - pose proof (Q_mult_le_r t u 0 t0 (Q_lt_le _ _ un)) as h.
    assert (e : 0 * t = 0) by q_ring. rewrite e in h. linarith.
  - assert (e : u * t = - u * - t) by q_ring. rewrite e.
    exact (Q_le_trans _ _ _ (Q_mult_le_r (- t) (- u) w ltac:(linarith) ltac:(linarith))
             (Q_mult_le_l w (- t) M w0 ltac:(linarith))).
Qed.

(** * 3. Differences of products over a box *)

Lemma diff_bound (a b c d Mx My s s' t t' : Q)
  (hs : a ≤ s) (hs' : s ≤ b) (ht : c ≤ t) (ht' : t ≤ d)
  (hu : a ≤ s') (hu' : s' ≤ b) (hv : c ≤ t') (hv' : t' ≤ d)
  (mx : - Mx ≤ s') (mx' : s' ≤ Mx) (my : - My ≤ t) (my' : t ≤ My)
  : s * t - s' * t' ≤ (b - a) * My + Mx * (d - c).
Proof.
  pose proof (prod_bound (s - s') t (b - a) My ltac:(linarith) ltac:(linarith) my my') as h1.
  pose proof (prod_bound (t - t') s' (d - c) Mx ltac:(linarith) ltac:(linarith) mx mx') as h2.
  assert (e1 : s * t - s' * t' = (s - s') * t + (t - t') * s') by q_ring.
  assert (e2 : Mx * (d - c) = (d - c) * Mx) by q_ring.
  rewrite e1, e2. linarith.
Qed.

Example corner_example : (0 : Q) * 0 ≤ 0 * 0 := Q_le_refl _.
