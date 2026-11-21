(** Almost-sure convergence of stochastic gradient descent. With the
    setting of [Optimization/StochasticSets] (iterates
    [X (t+1) = X t - γ t G t], [γ t ≥ 0], conditionally unbiased
    stochastic gradients whose noise has conditional second moment at
    most [σ²]), that file's bound
    [E (|X (t+1) - xs|² | F t) ≤ |X t - xs|² - Z t + γ t² σ²] is the
    hypothesis of the Robbins-Siegmund lemma
    ([Probability/RobbinsSiegmund]) when [Σ γ t²] is finite. It gives,
    almost surely: for [f] [L]-smooth and convex with [2 γ t L ≤ 1],
    [|X t - xs|²] converges and [Σ γ t (f (X t) - f xs)] is finite; for
    [f] also [μ]-strongly convex with [γ t L ≤ 1] and [Σ γ t] divergent,
    [|X t - xs|² → 0], since then [Z t = γ t μ |X t - xs|²] with
    [Σ γ t μ] divergent.

    Original. Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, whose setting
    [Optimization/StochasticSets] follows, prove rates in expectation
    only and state no almost-sure convergence of SGD; the method is
    Robbins and Siegmund (1971), not read here.

    Contents:
    1. Almost-sure convergence

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Orders.
From Quince.Hierarchy Require Import HPropLattice.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sequences Series ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal Integrable
  IndicatorReal AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration Martingale
  RobbinsSiegmund.
From Quince.Optimization Require Import ConvexVec Smooth GradientDescentLinear StochasticGradient
  StochasticUnbiased StochasticSets.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
(** * 1. Almost-sure convergence *)

Section AlmostSure.

  Context {Om : Type} `{IsSigmaAlgebra Om} (P : (Om -> HProp) -> R) {n : nat}
    (g : fvec (R := R) n -> fvec (R := R) n) (xs : fvec (R := R) n)
    (X G : nat -> Om -> fvec (R := R) n) (F : nat -> (Om -> HProp) -> Type) `{!IsFiltration F}
    (gam : nat -> R) (hstep : forall t w, X (S t) w = X t w - scalar (gam t) (G t w)) (sigma2 : R).

  Local Notation pm := (pmeasure P).
  Local Notation D t := (fun w => dot (X t w - xs) (X t w - xs)).

  Context (hg0 : forall t, 0 ≤ gam t) (hs2 : 0 ≤ sigma2) (S2 : R)
    (hS2 : forall T, sum_range (fun t => gam t * gam t) T ≤ S2).

  Lemma sgd_noise_sum_le `{ua : Univalence}
      (T : nat) : sum_range (fun t => gam t * gam t * sigma2) T ≤ S2 * sigma2.
  Proof.
    rewrite <- (sum_range_mult_r sigma2 (fun t => gam t * gam t) T).
    exact (Rmult_le_compat_r _ _ _ hs2 (hS2 T)).
  Qed.

  Lemma isprocess_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsConditionallyUnbiased0 : !IsConditionallyUnbiased P g X G F}
      (hd : forall t, IsIntegrable pm (D t)) : IsProcess pm F (fun t => D t).
  Proof. exact {| process_adapted := measurable_dist P g xs X G F ; process_integrable := hd |}. Qed.

  (** For [f] [L]-smooth and convex with minimiser [xs], [f (X t)] known
      at time [t], [2 γ t L ≤ 1] and [Σ γ t²] finite, almost surely
      [|X t - xs|²] converges and [Σ γ t (f (X t) - f xs)] is finite. *)
  Theorem sgd_almost_sure_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{IsConditionallyUnbiased0 : !IsConditionallyUnbiased P g X G F}
      (hvar : forall t A, F t A
            -> sint (pmeasure P) A (fun w => dot (sgd_noise g X G t w) (sgd_noise g X G t w))
               ≤ sigma2 * P A)
      (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    `{!IsSGDIntegrable P g xs X G f} (hfm : forall t, @IsMeasurableMap Om R (F t) _ (fun w => f (X t w)))
    (hf : IsSmoothVec L f g) (hc : IsSupportedOnVec ⊤ f g) (hmin : forall y, f xs ≤ f y)
    (hgL : forall t, gam t * (L + L) ≤ 1)
    : ae pm (fun w => prod {l : R & Un_cv (fun t => D t w) l}
                         {s : R & infinite_sum (fun t => gam t * (f (X t w) - f xs)) s}).
  Proof.
    pose proof (isprocess_dist (fun t => _)).
    assert (pz : IsProcess pm F (fun t w => gam t * (f (X t w) - f xs))).
    { constructor; [| intros t; exact _]. intros t.
      exact (@measurable_real_scal Om (F t) (filtration_sigma t) _ _ (gam t) _
               (@measurable_real_plus Om (F t) (filtration_sigma t) _ _ _ _ (hfm t)
                  (@measurable_real_const Om (F t) (filtration_sigma t) _ _ (- f xs)))). }
    assert (hz : forall t w, 0 ≤ gam t * (f (X t w) - f xs)).
    { intros t w. pose proof (hmin (X t w)).
      assert (d : 0 ≤ f (X t w) - f xs) by linarith. exact (Rmult_le_pos _ _ (hg0 t) d). }
    exact (robbins_siegmund P F (fun t w => D t w) (fun t w => gam t * (f (X t w) - f xs))
             (fun t w => dot_self_nonneg _) hz (fun t => gam t * gam t * sigma2)
             (fun t => Rmult_le_pos _ _ (Rmult_le_pos _ _ (hg0 t) (hg0 t)) hs2) (S2 * sigma2)
             sgd_noise_sum_le
             (fun t A a => sgd_step_sets_convex P g xs X G F gam hstep sigma2 hvar L hL f hf hc hmin t (hg0 t) (hgL t) A a)).
  Qed.

  (** For [f] also [μ]-strongly convex, [γ t L ≤ 1], [Σ γ t²] finite and
      [Σ γ t] divergent, [X t → xs] almost surely: [|X t - xs|² → 0]. *)
  Theorem sgd_almost_sure_strongly_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{IsConditionallyUnbiased0 : !IsConditionallyUnbiased P g X G F}
      (hvar : forall t A, F t A
            -> sint (pmeasure P) A (fun w => dot (sgd_noise g X G t w) (sgd_noise g X G t w))
               ≤ sigma2 * P A)
      (L mu : R) (hL : 0 < L) (hmu : 0 < mu)
    (f : fvec (R := R) n -> R) `{!IsSGDIntegrable P g xs X G f} (hf : IsSmoothVec L f g)
    (hs : IsStronglyConvexVec mu f g) (hmin : forall y, f xs ≤ f y)
    (hgL : forall t, gam t * L ≤ 1) (hdiv : cv_infty (sum_range gam))
    : ae pm (fun w => Un_cv (fun t => D t w) 0).
  Proof.
    pose proof (isprocess_dist (fun t => _)).
    assert (pz : IsProcess pm F (fun t w => gam t * mu * D t w)).
    { constructor; [| intros t; exact _]. intros t.
      exact (@measurable_real_scal Om (F t) (filtration_sigma t) _ _ (gam t * mu) _
               (measurable_dist P g xs X G F t)). }
    assert (ha : forall t, 0 ≤ gam t * mu)
      by (intros t; exact (Rmult_le_pos _ _ (hg0 t) (Rlt_le_incl _ _ hmu))).
    exact (robbins_siegmund_zero P F (fun t w => D t w) (fun t w => gam t * mu * D t w)
             (fun t w => dot_self_nonneg _) (fun t w => Rmult_le_pos _ _ (ha t) (dot_self_nonneg _))
             (fun t => gam t * gam t * sigma2)
             (fun t => Rmult_le_pos _ _ (Rmult_le_pos _ _ (hg0 t) (hg0 t)) hs2) (S2 * sigma2)
             sgd_noise_sum_le
             (fun t A a => sgd_step_sets_strongly_convex P g xs X G F gam hstep sigma2 hvar L mu hL f hf hs hmin t (hg0 t) (hgL t) A a)
             (fun t => gam t * mu) ha (cv_infty_sum_scal gam mu hmu hdiv)
             (fun t w => Rle_refl _)).
  Qed.

End AlmostSure.
