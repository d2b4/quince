(** Locators for products. A locator of [x] and one of [y] give one of
    [x * y], over any Archimedean constructive ordered field. Coq-HoTT's
    Analysis.Locator leaves this case open. Rational lower bounds
    [a < x] and [c < y] shift both factors to positive ones, since
    [x y = (x - a) (y - c) + (c (x - a) + (a (y - c) + a c))], and sums
    and rational multiples of located elements are located
    (Numbers/LocatorArith, LocatorScale). A product of positive located
    elements is located by tight bounds, the gap between its rational
    bounds made smaller than [r - q] by a crude upper bound of each
    factor. No sign of [x] or [y] is decided: only signs of rationals
    are.

    Original (Coq-HoTT `Analysis.Locator`, whose `locator_times` is
    aborted, for the statement only).

    Contents:
    1. Products of positive elements
    2. Products
    3. Examples

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsField, RationalsOrder,
    RationalsOrderedField, RationalsMinMax, RationalsConstructive,
    RationalsTactic, QPos, OfQConstructive, ConstructiveReals, Linarith,
    Locator, LocatorBounds, LocatorArith, LocatorScale, Hierarchy
    Operations, Notations, Orders, Apartness, Monoid, Group, Ring,
    ApartRing, Field, ConstructiveField, PseudoOrder, PseudoOrderedRing,
    LatticeOfOrder, ConstructiveOrderedField, OrderedRing, OrderedField;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  ApartRing Field ConstructiveField PseudoOrder PseudoOrderedRing LatticeOfOrder
  ConstructiveOrderedField OrderedRing OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsField RationalsOrder
  RationalsOrderedField RationalsMinMax RationalsConstructive RationalsTactic QPos
  OfQConstructive ConstructiveReals Linarith Locator LocatorBounds LocatorArith
  LocatorScale.
Local Open Scope hierarchy_scope.

(** * 1. Products of positive elements *)

(** The gap between the rational bounds of a product: with [d] at most
    [1] and at most [(r - q) / (Bx + By + 2)], and [0 ≤ u ≤ Bx],
    [0 ≤ v ≤ By], the gap [(u + d) (v + d) - u v] is below [r - q]. *)
Lemma Q_gap_lt (q r Bx By u v d : Q) (p : q < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
  (hBx : u ≤ Bx) (hBy : v ≤ By) (hd0 : 0 < d) (hd1 : d ≤ 1)
  (hdK : d ≤ (r - q) / (Bx + By + 2)) : d * (u + v + d) < r - q.
Proof.
  assert (pK : 0 < Bx + By + 2) by linarith.
  pose proof (Q_mult_lt_l d (u + v + d) (Bx + By + 2) hd0 ltac:(linarith)) as h1.
  pose proof (Q_mult_le_r (Bx + By + 2) _ _ (Q_lt_le _ _ pK) hdK) as h2.
  assert (h3 : (r - q) / (Bx + By + 2) * (Bx + By + 2) = r - q).
  { q_field. intro h. exact (match Q_pos_ne_zero _ pK (Qeq_paths _ _ h) with end). }
  rewrite h3 in h2. linarith.
Qed.

Section Positive.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F} (arch : IsCofArchimedean F).

  (** Upper bounds [Rx], [Ry] fix the width [d]; tight bounds [u], [v]
      of width [d], raised to [0], put [x * y] strictly between [u v]
      and [(u + d) (v + d)], whose gap is below [r - q]. Then either
      [q < u v] or [(u + d) (v + d) < r]. *)
  Definition locator_times_pos {x y : F} (px : 0 < x) (py : 0 < y)
    (l : locator x) (m : locator y) : locator (x * y).
  Proof.
    intros q r p.
    destruct (upper_bound arch l) as [Rx xR], (upper_bound arch m) as [Ry yR].
    pose proof (Q_le_max_r Rx 0) as hBx. pose proof (Q_le_max_r Ry 0) as hBy.
    assert (pK : 0 < (r - q) / (Q_max Rx 0 + Q_max Ry 0 + 2)).
    { apply (strict_ordered_ring_mult_pos _ _); [linarith | apply Q_inv_pos; linarith]. }
    pose (d := (Q_min 1 ((r - q) / (Q_max Rx 0 + Q_max Ry 0 + 2));
                Q_lt_min 0 _ _ strict_ordered_ring_zero_lt_one pK) : Qpos).
    destruct (tight_bound arch l d) as [u [ux xu]], (tight_bound arch m d) as [v [vy yv]].
    pose proof (cof_of_Q_lt_reflect _ _ (transitivity ux xR)) as uR.
    pose proof (cof_of_Q_lt_reflect _ _ (transitivity vy yR)) as vR.
    pose proof (Q_le_max_l u 0) as hu. pose proof (Q_le_max_r u 0) as hu0.
    pose proof (Q_le_max_l v 0) as hv. pose proof (Q_le_max_r v 0) as hv0.
    assert (ux' : cof_of_Q (Q_max u 0) < x).
    { refine (Q_max_case (fun t => cof_of_Q t < x) u 0 ux _). rewrite cof_of_Q_zero. exact px. }
    assert (vy' : cof_of_Q (Q_max v 0) < y).
    { refine (Q_max_case (fun t => cof_of_Q t < y) v 0 vy _). rewrite cof_of_Q_zero. exact py. }
    assert (xu' : x < cof_of_Q (Q_max u 0 + d.1)).
    { refine (pseudo_lt_le_trans _ _ _ xu (cof_of_Q_le _ _ _)). linarith. }
    assert (yv' : y < cof_of_Q (Q_max v 0 + d.1)).
    { refine (pseudo_lt_le_trans _ _ _ yv (cof_of_Q_le _ _ _)). linarith. }
    pose proof (cof_mult_lt_mult _ _ x y hu0 px py ux' vy') as hL.
    pose proof (mult_lt_cof_mult _ _ x y px py xu' yv') as hU.
    assert (hBu : Q_max u 0 ≤ Q_max Rx 0).
    { refine (Q_max_case (fun t => t ≤ Q_max Rx 0) u 0 _ hBx).
      pose proof (Q_le_max_l Rx 0). linarith. }
    assert (hBv : Q_max v 0 ≤ Q_max Ry 0).
    { refine (Q_max_case (fun t => t ≤ Q_max Ry 0) v 0 _ hBy).
      pose proof (Q_le_max_l Ry 0). linarith. }
    pose proof (Q_gap_lt q r _ _ _ _ d.1 p hu0 hv0 hBu hBv d.2
                  (Q_min_le_l _ _) (Q_min_le_r _ _)) as hg.
    destruct (Q_le_lt_dec (Q_max u 0 * Q_max v 0) q) as [Lq | qL].
    - right. refine (transitivity hU (cof_of_Q_lt _ _ _)). linarith.
    - left. exact (transitivity (cof_of_Q_lt _ _ qL) hL).
  Defined. (* data: the choice is computed with *)

End Positive.

(** * 2. Products *)

Section Products.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F} (arch : IsCofArchimedean F).

  (** With rational lower bounds [a < x] and [c < y], the factors
      [x - a] and [y - c] are positive, and
      [x y = (x - a) (y - c) + (c (x - a) + (a (y - c) + a c))]. *)
  Definition locator_times {x y : F} (l : locator x) (m : locator y) : locator (x * y).
  Proof.
    destruct (lower_bound arch l) as [a ax], (lower_bound arch m) as [c cy].
    pose proof (fst (pseudo_lt_minus_pos _ _) ax) as pz.
    pose proof (fst (pseudo_lt_minus_pos _ _) cy) as pw.
    pose (lz := locator_transport (ap (plus x) (cof_of_Q_neg a))
                  (locator_plus arch l (locator_of_Q (- a)))).
    pose (lw := locator_transport (ap (plus y) (cof_of_Q_neg c))
                  (locator_plus arch m (locator_of_Q (- c)))).
    refine (locator_transport _
              (locator_plus arch (locator_times_pos arch pz pw lz lw)
                 (locator_plus arch (locator_scale c lz)
                    (locator_plus arch (locator_scale a lw) (locator_of_Q (a * c)))))).
    rewrite cof_of_Q_mult. refine ((mult_shift _ _ _ _)^ @ _).
    exact (ap011 mult (group_inv_op_cancel_r (op := plus) x _)
             (group_inv_op_cancel_r (op := plus) y _)).
  Defined. (* data: the choice is computed with *)

End Products.

(** * 3. Examples *)

Section Examples.

  Context `{Funext}.
  #[local] Existing Instances recip_Q isconstructiveorderedfield_Q.

  Example locator_times_pos_Q
    : locator (F := Q) (cof_of_Q (frac 1 2 tt) * cof_of_Q 3)
    := locator_times_pos iscofarchimedean_Q (cof_of_Q_pos (frac 1 2 tt) idpath)
         (cof_of_Q_pos 3 idpath) (locator_of_Q _) (locator_of_Q _).

  (** Computing an answer of [locator_times] at [Q] runs the bounded
      searches of LocatorBounds on fine grids; at [1/2] and [-3] it did
      not finish in ninety seconds when tried (2026-10-23), so the
      example only builds the locator. *)
  Example locator_times_Q
    : locator (F := Q) (cof_of_Q (frac 1 2 tt) * cof_of_Q (- 3))
    := locator_times iscofarchimedean_Q (locator_of_Q _) (locator_of_Q _).

End Examples.
