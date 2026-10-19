(** Minkowski's inequality: for [1 ≤ p] the [Lᵖ] norm satisfies the
    triangle inequality, [‖f + g‖ₚ ≤ ‖f‖ₚ + ‖g‖ₚ]. For any [a > ‖f‖ₚ]
    and [b > ‖g‖ₚ], the convexity of [x ↦ xᵖ] at the weights
    [a / (a + b)] and [b / (a + b)] bounds [|f + g|ᵖ] pointwise, and the
    integral of the bound is at most [(a + b)ᵖ]; letting [a] and [b]
    descend to the norms gives the inequality, with no separate case for
    a zero norm.

    Re-proved from FormalML ProbTheory/RandomVariableLpR ([Minkowski_rv],
    [Minkowski_1], [Minkowski_2], [Minkowski_lt], [Minkowski]; the
    module names no author; IBM's FormalML project).
    Changes: over any [[0, ∞]]-valued measure and section 13's integral
    in place of FormalML's expectation; the bound taken at [a] and [b]
    strictly above the norms, so the three cases upstream distinguishes
    by which norms are zero become one limit.

    Contents:
    1. The bound above the norms
    2. Minkowski's inequality

    Layer: Measure.
    Dependencies: LpIntegrable, Integrable, IntegralLinear,
    MeasurableReal, Measure, Borel, MeasurableMap, SigmaAlgebra,
    ExtendedReal; Analysis RealPower, Young; Numbers Linarith; Reals
    Axioms, Ring, Order, Inequalities, Abs, AbsTriangle; Hierarchy
    Operations, Notations, Orders, OrderedRing; HoTT Basics, Types,
    ExcludedMiddle.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower Young.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear LpIntegrable.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Lemma le_of_le_plus_eps (x y : R) (h : forall eps, 0 < eps -> x ≤ y + eps) : x ≤ y.
Proof.
  destruct (Rle_lt_dec x y) as [l | l]; [exact l |].
  assert (he : 0 < (x - y) / 2) by linarith.
  pose proof (h _ he). linarith.
Qed.

Example le_of_le_plus_eps_zero : (0 : R) ≤ 0.
Proof. refine (le_of_le_plus_eps 0 0 (fun eps he => _)). linarith. Qed.

Section Minkowski.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (p : R) (hp : 1 ≤ p) (f g : X -> R) `{!IsLp mu p f} `{!IsLp mu p g}.

  Local Instance islp_fg : IsLp mu p (fun x => f x + g x) := islp_plus mu p hp f g.

  (** * 1. The bound above the norms *)

  Lemma minkowski_above (a b : R) (ha : lp_norm mu p f < a) (hb : lp_norm mu p g < b)
    : lp_integral mu p (fun x => f x + g x) ≤ power (a + b) p.
  Proof.
    assert (hp0 : 0 < p) by (pose proof Rlt_0_1; linarith).
    pose proof (lp_norm_nonneg mu p f). pose proof (lp_norm_nonneg mu p g).
    assert (ha0 : 0 < a) by linarith. assert (hb0 : 0 < b) by linarith.
    assert (hs : 0 < a + b) by linarith.
    pose proof (power_pos a p ha0) as hPa. pose proof (power_pos b p hb0) as hPb.
    pose proof (power_pos (a + b) (p - 1) hs) as hPs.
    pose (c1 := power (a + b) (p - 1) * (a / power a p)).
    pose (c2 := power (a + b) (p - 1) * (b / power b p)).
    assert (hc1 : 0 ≤ c1).
    { unfold c1. pose proof (Rinv_pos _ hPa). apply Rmult_le_pos; [linarith |].
      apply Rmult_le_pos; linarith. }
    assert (hc2 : 0 ≤ c2).
    { unfold c2. pose proof (Rinv_pos _ hPb). apply Rmult_le_pos; [linarith |].
      apply Rmult_le_pos; linarith. }
    assert (e : integral mu (fun x => c1 * power (Rabs (f x)) p + c2 * power (Rabs (g x)) p)
                = c1 * lp_integral mu p f + c2 * lp_integral mu p g).
    { rewrite (integral_plus mu _ _), (integral_scal mu _ _), (integral_scal mu _ _). reflexivity. }
    assert (K1 : lp_integral mu p (fun x => f x + g x)
                 ≤ c1 * lp_integral mu p f + c2 * lp_integral mu p g).
    { refine (Rle_rewrite_r e (integral_mono mu _ _ _)). intros x.
      refine (Rle_rewrite_r _ (Rle_trans _ _ _
                (power_le_base _ _ p (Rlt_le_incl _ _ hp0) (Rabs_triang (f x) (g x)))
                (power_minkowski _ _ a b p (Rabs_pos _) (Rabs_pos _) ha0 hb0 hp))).
      unfold c1, c2. field_lra. }
    rewrite <- (lp_norm_power mu p hp0 f), <- (lp_norm_power mu p hp0 g) in K1.
    pose proof (Rmult_le_compat_l c1 _ _ hc1
                  (power_le_base _ _ p (Rlt_le_incl _ _ hp0) (Rlt_le_incl _ _ ha))) as K2.
    pose proof (Rmult_le_compat_l c2 _ _ hc2
                  (power_le_base _ _ p (Rlt_le_incl _ _ hp0) (Rlt_le_incl _ _ hb))) as K3.
    assert (E1 : c1 * power a p = power (a + b) (p - 1) * a) by (unfold c1; field_lra).
    assert (E2 : c2 * power b p = power (a + b) (p - 1) * b) by (unfold c2; field_lra).
    assert (E3 : power (a + b) p = power (a + b) (p - 1) * a + power (a + b) (p - 1) * b).
    { rewrite (power_pred (a + b) p hs). ring_paths. }
    rewrite E1 in K2. rewrite E2 in K3. rewrite E3. linarith.
  Qed.

  (** * 2. Minkowski's inequality *)

  Theorem minkowski
    : lp_norm mu p (fun x => f x + g x) ≤ lp_norm mu p f + lp_norm mu p g.
  Proof.
    assert (hp0 : 0 < p) by (pose proof Rlt_0_1; linarith).
    pose proof (Rinv_pos p hp0) as hp'.
    apply le_of_le_plus_eps. intros eps heps.
    assert (ha : lp_norm mu p f < lp_norm mu p f + eps / 2) by linarith.
    assert (hb : lp_norm mu p g < lp_norm mu p g + eps / 2) by linarith.
    pose proof (minkowski_above _ _ ha hb) as K.
    pose proof (power_le_base _ _ (/ p) (Rlt_le_incl _ _ hp') K) as K'.
    pose proof (lp_norm_nonneg mu p f). pose proof (lp_norm_nonneg mu p g).
    assert (hs : 0 ≤ lp_norm mu p f + eps / 2 + (lp_norm mu p g + eps / 2)) by linarith.
    rewrite (power_inv_cancel _ p hs hp0) in K'.
    unfold lp_norm at 1. linarith.
  Qed.

End Minkowski.

Corollary minkowski_minus `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
  (p : R) (hp : 1 ≤ p) (f g : X -> R) `{!IsLp mu p f} `{!IsLp mu p g}
  : lp_norm mu p (fun x => f x - g x) ≤ lp_norm mu p f + lp_norm mu p g.
Proof.
  rewrite <- (lp_norm_opp mu p g). exact (minkowski mu p hp f (fun x => - g x)).
Qed.
