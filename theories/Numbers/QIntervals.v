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
    RationalsMinMax, Hierarchy Operations, Notations, OrderedRing; HoTT
    Basics, Types; Stdlib Setoid, Morphisms, Ring.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax.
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

Lemma Q_neg_le_swap (w u : Q) : - w ≤ u -> - u ≤ w.
Proof.
  intro p. assert (e : - - w = w) by q_ring. exact (Q_le_rewrite_r e (Q_neg_le _ _ p)).
Qed.

Lemma Q_bound_nonneg (w u : Q) : - w ≤ u -> u ≤ w -> 0 ≤ w.
Proof.
  intros p q. destruct (Q_le_lt_dec 0 w) as [h | h]; [exact h |].
  pose proof (Q_le_trans _ _ _ p q) as r.
  assert (n0 : - (0 : Q) = 0) by q_ring.
  pose proof (Q_lt_rewrite_l n0 (Q_neg_lt w 0 h)) as h'.
  exact (Empty_rec (Q_lt_not_le _ _ (Q_lt_trans _ _ _ h h') r)).
Qed.

Lemma prod_bound (u t w M : Q) : - w ≤ u -> u ≤ w -> - M ≤ t -> t ≤ M -> u * t ≤ w * M.
Proof.
  intros p1 p2 p3 p4.
  pose proof (Q_bound_nonneg w u p1 p2) as w0.
  pose proof (Q_bound_nonneg M t p3 p4) as M0.
  pose proof (ordered_ring_mult_nonneg w M w0 M0) as wM.
  destruct (Q_le_lt_dec 0 u) as [u0 | un], (Q_le_lt_dec 0 t) as [t0 | tn].
  - exact (Q_le_trans _ _ _ (Q_mult_le_l u t M u0 p4) (Q_mult_le_r M u w M0 p2)).
  - refine (Q_le_trans _ _ _ (Q_le_rewrite_r (_ : u * 0 = 0)
              (Q_mult_le_l u t 0 u0 (Q_lt_le _ _ tn))) wM). q_ring.
  - refine (Q_le_trans _ _ _ (Q_le_rewrite_r (_ : 0 * t = 0)
              (Q_mult_le_r t u 0 t0 (Q_lt_le _ _ un))) wM). q_ring.
  - assert (n0 : - (0 : Q) = 0) by q_ring.
    pose proof (Q_le_rewrite_l n0 (Q_neg_le t 0 (Q_lt_le _ _ tn))) as nt.
    refine (Q_le_rewrite_l (_ : - u * - t = u * t) _); [q_ring |].
    exact (Q_le_trans _ _ _ (Q_mult_le_r (- t) (- u) w nt (Q_neg_le_swap w u p1))
             (Q_mult_le_l w (- t) M w0 (Q_neg_le_swap M t p3))).
Qed.

(** * 3. Differences of products over a box *)

Lemma Q_sub_bounds (a b s s' : Q) : a ≤ s -> s ≤ b -> a ≤ s' -> s' ≤ b
  -> (- (b - a) ≤ s - s') * (s - s' ≤ b - a).
Proof.
  intros p1 p2 p3 p4. split.
  - assert (e : a + - b = - (b - a)) by q_ring.
    exact (Q_le_rewrite_l e (Q_plus_le_compat _ _ _ _ p1 (Q_neg_le _ _ p4))).
  - exact (Q_plus_le_compat _ _ _ _ p2 (Q_neg_le _ _ p3)).
Qed.

Lemma diff_bound (a b c d Mx My s s' t t' : Q)
  (hs : a ≤ s) (hs' : s ≤ b) (ht : c ≤ t) (ht' : t ≤ d)
  (hu : a ≤ s') (hu' : s' ≤ b) (hv : c ≤ t') (hv' : t' ≤ d)
  (mx : - Mx ≤ s') (mx' : s' ≤ Mx) (my : - My ≤ t) (my' : t ≤ My)
  : s * t - s' * t' ≤ (b - a) * My + Mx * (d - c).
Proof.
  destruct (Q_sub_bounds a b s s' hs hs' hu hu') as [l1 r1].
  destruct (Q_sub_bounds c d t t' ht ht' hv hv') as [l2 r2].
  refine (Q_le_rewrite_l (_ : (s - s') * t + (t - t') * s' = s * t - s' * t') _); [q_ring |].
  refine (Q_le_rewrite_r (_ : (b - a) * My + (d - c) * Mx = (b - a) * My + Mx * (d - c)) _);
    [q_ring |].
  exact (Q_plus_le_compat _ _ _ _ (prod_bound _ _ _ _ l1 r1 my my')
           (prod_bound _ _ _ _ l2 r2 mx mx')).
Qed.

Example corner_example : (0 : Q) * 0 ≤ 0 * 0 := Q_le_refl _.
