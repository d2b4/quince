(** Narrow boxes decide: for rationals [q < r] and cuts [x], [y], merely
    some box for [x] and [y] has [q] below all four corner products or
    [r] above all four. A coarse box of width 1 bounds both sides by
    [Mx] and [My]; a box of width [ε = (r - q) / (Mx + My + 1)] inside it
    has all corner products within [r - q] of one another, so if some
    corner is at most [q], every corner is below [r].

    Original; the locatedness of the product of cuts is the HoTT
    Book's (section 11.2), cited for its statement only.

    Contents:
    1. Corner products of a narrow box are close
    2. The decision

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, Linarith, QIntervals, Cuts, CutsApprox, CutsBox, Hierarchy
    Operations, Notations, OrderedRing; HoTT Basics, Types,
    Truncations; Stdlib Setoid, Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Linarith QIntervals Cuts CutsApprox
  CutsBox.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Corner products of a narrow box are close *)

Lemma box_close (a b c d Mx My e δ : Q)
  (hab : a ≤ b) (hcd : c ≤ d)
  (ma : - Mx ≤ a) (mb : b ≤ Mx) (mc : - My ≤ c) (md : d ≤ My)
  (pMx : 0 < Mx) (pMy : 0 < My) (wab : b - a ≤ e) (wcd : d - c ≤ e)
  (he : e * My + Mx * e < δ)
  (s s' t t' : Q) (hs : a ≤ s) (hs' : s ≤ b) (hu : a ≤ s') (hu' : s' ≤ b)
  (ht : c ≤ t) (ht' : t ≤ d) (hv : c ≤ t') (hv' : t' ≤ d)
  : s * t < s' * t' + δ.
Proof.
  pose proof (diff_bound a b c d Mx My s s' t t' hs hs' ht ht' hu hu' hv hv'
                (Q_le_trans _ _ _ ma hu) (Q_le_trans _ _ _ hu' mb)
                (Q_le_trans _ _ _ mc ht) (Q_le_trans _ _ _ ht' md)) as h.
  pose proof (Q_mult_le_r My _ _ (Q_lt_le _ _ pMy) wab).
  pose proof (Q_mult_le_l Mx _ _ (Q_lt_le _ _ pMx) wcd).
  linarith.
Qed.

(** * 2. The decision *)

Theorem box_decide (x y : Cut) (q r : Q) : q < r
  -> merely ({B : Box x y & corners_gt q (box_a B) (box_b B) (box_c B) (box_d B)}
             + {B : Box x y & corners_lt r (box_a B) (box_b B) (box_c B) (box_d B)}).
Proof.
  intro p. assert (pδ : 0 < r - q) by linarith. set (δ := r - q) in *.
  refine (Trunc_rec _ (cut_approx x 1 idpath)). intros [a0 [la0 ua0]].
  refine (Trunc_rec _ (cut_approx y 1 idpath)). intros [c0 [lc0 uc0]].
  set (Mx := Q_max (- a0) (a0 + 1)). set (My := Q_max (- c0) (c0 + 1)).
  assert (pMx : 0 < Mx) by exact (Q_bound_pos a0).
  assert (pMy : 0 < My) by exact (Q_bound_pos c0).
  set (K := Mx + My + 1).
  assert (pK : 0 < K) by (unfold K; linarith).
  set (e := δ / K).
  pose proof (strict_ordered_ring_mult_pos δ (/ K) pδ (Q_inv_pos K pK)) as pe.
  assert (he : e * My + Mx * e < δ).
  { assert (eK : e * K = δ).
    { unfold e. apply Qeq_paths. field. intro h.
      exact (match Q_pos_ne_zero K pK (Qeq_paths _ _ h) with end). }
    assert (eM : e * My + Mx * e = e * (Mx + My)) by q_ring.
    rewrite eM, <- eK. apply (Q_mult_lt_l e _ _ pe). unfold K. linarith. }
  refine (Trunc_rec _ (cut_approx x e pe)). intros [a1 [la1 ua1]].
  refine (Trunc_rec _ (cut_approx y e pe)). intros [c1 [lc1 uc1]].
  set (a := Q_max a1 a0). set (b := Q_min (a1 + e) (a0 + 1)).
  set (c := Q_max c1 c0). set (d := Q_min (c1 + e) (c0 + 1)).
  pose (B := Build_Box x y a b c d (Q_max_case (lower x) _ _ la1 la0)
               (Q_min_case (upper x) _ _ ua1 ua0) (Q_max_case (lower y) _ _ lc1 lc0)
               (Q_min_case (upper y) _ _ uc1 uc0)).
  pose proof (Q_lt_le _ _ (lower_lt_upper x a b (box_la B) (box_ub B))) as hab.
  pose proof (Q_lt_le _ _ (lower_lt_upper y c d (box_lc B) (box_ud B))) as hcd.
  destruct (Q_bound_interval a0 a (Q_le_max_r a1 a0) (Q_le_trans _ _ _ hab (Q_min_le_r _ _)))
    as [ma _].
  destruct (Q_bound_interval a0 b (Q_le_trans _ _ _ (Q_le_max_r a1 a0) hab) (Q_min_le_r _ _))
    as [_ mb].
  destruct (Q_bound_interval c0 c (Q_le_max_r c1 c0) (Q_le_trans _ _ _ hcd (Q_min_le_r _ _)))
    as [mc _].
  destruct (Q_bound_interval c0 d (Q_le_trans _ _ _ (Q_le_max_r c1 c0) hcd) (Q_min_le_r _ _))
    as [_ md].
  assert (wab : b - a ≤ e).
  { assert (h1 : b ≤ a1 + e) by exact (Q_min_le_l _ _).
    assert (h2 : a1 ≤ a) by exact (Q_le_max_l _ _). linarith. }
  assert (wcd : d - c ≤ e).
  { assert (h1 : d ≤ c1 + e) by exact (Q_min_le_l _ _).
    assert (h2 : c1 ≤ c) by exact (Q_le_max_l _ _). linarith. }
  pose proof (box_close a b c d Mx My e δ hab hcd ma mb mc md pMx pMy wab wcd he) as close.
  pose proof (Q_le_refl a) as ra. pose proof (Q_le_refl b) as rb.
  pose proof (Q_le_refl c) as rc. pose proof (Q_le_refl d) as rd.
  assert (finish : forall s' t', a ≤ s' -> s' ≤ b -> c ≤ t' -> t' ≤ d -> s' * t' ≤ q
                   -> corners_lt r a b c d).
  { intros s' t' h1 h2 h3 h4 k.
    assert (qr : q + δ = r) by (unfold δ; q_ring).
    assert (step : forall s t, a ≤ s -> s ≤ b -> c ≤ t -> t ≤ d -> s * t < r).
    { intros s t g1 g2 g3 g4.
      pose proof (close s s' t t' g1 g2 h1 h2 g3 g4 h3 h4). rewrite <- qr. linarith. }
    exact ((step a c ra hab rc hcd, step a d ra hab hcd rd),
           (step b c hab rb rc hcd, step b d hab rb hcd rd)). }
  apply tr.
  destruct (Q_le_lt_dec (a * c) q) as [k | g1]; [right; exact (B; finish a c ra hab rc hcd k) |].
  destruct (Q_le_lt_dec (a * d) q) as [k | g2]; [right; exact (B; finish a d ra hab hcd rd k) |].
  destruct (Q_le_lt_dec (b * c) q) as [k | g3]; [right; exact (B; finish b c hab rb rc hcd k) |].
  destruct (Q_le_lt_dec (b * d) q) as [k | g4]; [right; exact (B; finish b d hab rb hcd rd k) |].
  left. exact (B; ((g1, g2), (g3, g4))).
Qed.
