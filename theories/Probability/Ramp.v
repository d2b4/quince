(** Ramps between rays. For [a < b], [ramp a b] is the continuous
    function that is [1] up to [a], [0] from [b] on, and linear between:
    [ramp a b x = clamp 0 1 ((b - x) / (b - a))]. It lies between the
    indicators of the rays [(-∞, a]] and [(-∞, b]], so its expectation
    under a probability measure on the Borel reals lies between the
    distribution function at [a] and at [b]. WeakDistribution uses
    ramps as continuous test functions in place of the indicators.

    [clamp lo hi], the larger of [lo] and the smaller of [hi] and its
    argument, does not increase distances ([clamp_dist]), so it is
    continuous.

    Original over Reals MinMax, Analysis Continuity and Measure
    IndicatorReal; the ramps are the textbook approximations of the
    indicator of a half-line by continuous functions.

    Contents:
    1. Clamping does not increase distances
    2. The ramp
    3. The ramp between two indicators
    4. Examples

    Layer: Probability.
    Dependencies: Measure IndicatorReal, Borel; Analysis
    FunctionLimits, Continuity; Reals Axioms, Ring, Order, Inequalities,
    MinMax, Abs, Dist; Numbers Linarith; Hierarchy Operations,
    Notations, Orders, Ring, OrderedRing, OrderedField, HPropLattice;
    HoTT Basics, Types, Truncations, Universes.TruncType,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField
  HPropLattice.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FunctionLimits Continuity.
From Quince.Measure Require Import IndicatorReal Borel.

Local Open Scope hierarchy_scope.

(** * 1. Clamping does not increase distances *)

Lemma Rmax_dist (c y z : R) : Rdist (Rmax c y) (Rmax c z) ≤ Rdist y z.
Proof.
  unfold Rdist. pose proof (Rle_abs (y - z)) as h1. pose proof (Rle_abs (z - y)) as h2.
  rewrite Rabs_minus_sym in h2.
  pose proof (Rmax_l c z). pose proof (Rmax_r c z). pose proof (Rmax_l c y). pose proof (Rmax_r c y).
  assert (u : Rmax c y ≤ Rmax c z + Rabs (y - z)).
  { apply Rmax_lub; pose proof (Rabs_pos (y - z)); linarith. }
  assert (v : Rmax c z ≤ Rmax c y + Rabs (y - z)).
  { apply Rmax_lub; pose proof (Rabs_pos (y - z)); linarith. }
  apply Rabs_le; linarith.
Qed.

Lemma Rmin_dist (c y z : R) : Rdist (Rmin c y) (Rmin c z) ≤ Rdist y z.
Proof.
  unfold Rdist. pose proof (Rle_abs (y - z)) as h1. pose proof (Rle_abs (z - y)) as h2.
  rewrite Rabs_minus_sym in h2.
  pose proof (Rmin_l c z). pose proof (Rmin_r c z). pose proof (Rmin_l c y). pose proof (Rmin_r c y).
  assert (u : Rmin c z - Rabs (y - z) ≤ Rmin c y).
  { apply Rmin_glb; pose proof (Rabs_pos (y - z)); linarith. }
  assert (v : Rmin c y - Rabs (y - z) ≤ Rmin c z).
  { apply Rmin_glb; pose proof (Rabs_pos (y - z)); linarith. }
  apply Rabs_le; linarith.
Qed.

Lemma clamp_dist (lo hi y z : R) : Rdist (clamp lo hi y) (clamp lo hi z) ≤ Rdist y z.
Proof. exact (Rle_trans _ _ _ (Rmax_dist lo _ _) (Rmin_dist hi y z)). Qed.

Lemma continuity_pt_clamp (lo hi x0 : R) : continuity_pt (clamp lo hi) x0.
Proof.
  apply continuity_pt_of_full. intros eps peps.
  exact (tr (eps; (peps, fun x hx => Rle_lt_trans _ _ _ (clamp_dist lo hi x x0) hx))).
Qed.

(** * 2. The ramp *)

Definition ramp (a b x : R) : R := clamp 0 1 (/ (b - a) * (b - x)).

Lemma continuity_pt_ramp (a b x0 : R) : continuity_pt (ramp a b) x0.
Proof.
  refine (continuity_pt_comp (fun x => / (b - a) * (b - x)) (clamp 0 1) x0 _
            (continuity_pt_clamp 0 1 _)).
  exact (continuity_pt_scal _ _ x0 (continuity_pt_minus _ _ x0 (continuity_pt_const b x0)
                                      (continuity_pt_id x0))).
Qed.

Lemma ramp_nonneg (a b x : R) : 0 ≤ ramp a b x.
Proof. exact (clamp_lo 0 1 _). Qed.

Lemma ramp_le_one (a b x : R) : ramp a b x ≤ 1.
Proof. exact (clamp_hi 0 1 _ (Rlt_le_incl _ _ Rlt_0_1)). Qed.

Lemma ramp_abs (a b x : R) : Rabs (ramp a b x) ≤ 1.
Proof. apply Rabs_le; pose proof (ramp_nonneg a b x); pose proof (ramp_le_one a b x); linarith. Qed.

Section Ramp.

  Context (a b : R) (hab : a < b).

  Let hinv : 0 < / (b - a) := Rinv_pos (b - a) ltac:(linarith).

  Lemma ramp_left (x : R) (hx : x ≤ a) : ramp a b x = 1.
  Proof.
    apply (clamp_above 0 1 _ (Rlt_le_incl _ _ Rlt_0_1)).
    assert (e : / (b - a) * (b - a) = 1).
    { apply Rinv_l_left. intro p. assert (q : 0 < b - a) by linarith. rewrite p in q.
      exact (Rlt_irrefl _ q). }
    rewrite <- e. apply (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hinv)). linarith.
  Qed.

  Lemma ramp_right (x : R) (hx : b ≤ x) : ramp a b x = 0.
  Proof.
    apply clamp_below.
    assert (e : / (b - a) * 0 = 0) by ring_paths.
    rewrite <- e. apply (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hinv)). linarith.
  Qed.

End Ramp.

(** * 3. The ramp between two indicators *)

Section Indicators.

  Context `{Univalence} `{ExcludedMiddle} (a b : R) (hab : a < b).

  Lemma rind_le_ramp (x : R) : rind (ray_le a) x ≤ ramp a b x.
  Proof.
    destruct (Rle_lt_dec x a) as [h | h].
    - rewrite (rind_in _ x h), (ramp_left a b hab x h). exact (Rle_refl 1).
    - rewrite (rind_out _ x (fun k => Rlt_not_le _ _ h k)). exact (ramp_nonneg a b x).
  Qed.

  Lemma ramp_le_rind (x : R) : ramp a b x ≤ rind (ray_le b) x.
  Proof.
    destruct (Rle_lt_dec x b) as [h | h].
    - rewrite (rind_in _ x h). exact (ramp_le_one a b x).
    - rewrite (ramp_right a b hab x (Rlt_le_incl _ _ h)). exact (rind_nonneg _ x).
  Qed.

End Indicators.

(** * 4. Examples *)

Example ramp_at (a b x : R) : ramp a b x = clamp 0 1 (/ (b - a) * (b - x)) := idpath.

Example ramp_zero_one_at_zero : ramp 0 1 0 = 1 := ramp_left 0 1 Rlt_0_1 0 (Rle_refl 0).
