(** Weak convergence and distribution functions. If laws [Q n] on the
    reals converge weakly to [Q0], their distribution functions converge
    to that of [Q0] at each point [t] where it is continuous
    ([weak_conv_distribution]); for random variables, [P (f n ≤ t)]
    tends to [P (f0 ≤ t)] at each continuity point of [t ↦ P (f0 ≤ t)]
    ([converges_in_distribution_cdf]).

    The indicator of [(-∞, t]] is not continuous, so it is squeezed
    between two Ramp functions: [ramp t (t + s)] above it and
    [ramp (t - s) t] below it. Their expectations converge, and they are
    within the distribution function of [Q0] at [t + s] and at [t - s],
    which continuity at [t] brings within [ε / 2] of its value at [t].

    Original over WeakConvergence, Ramp and DistributionFunction; Avigad,
    Hölzl and Serafin, A formally verified proof of the central limit
    theorem, arXiv 1405.7012v3, section 4.1 (pages 24 and 25), the
    Portmanteau theorem's condition 3 giving condition 1, for the
    statement: one direction of the theorem's equivalence. Their proof
    of this direction, approximating the indicator by continuous
    functions, is sketched on page 26.

    Contents:
    1. Ramps against the distribution function
    2. Distribution functions at continuity points
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Integrable IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  DistributionFunction Ramp WeakConvergence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section WeakDistribution.


  (** * 1. Ramps against the distribution function *)

  Section Ramps.

    Context (Q : (R -> HProp) -> R) (a b : R) (hab : a < b).

    #[local] Instance measurable_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
        : IsMeasurableMap (ramp a b)
      := measurable_continuous_R (ramp a b) (continuity_pt_ramp a b).

    #[local] Instance integrable_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} : IsIntegrable (pmeasure Q) (ramp a b)
      := integrable_bounded Q (ramp a b) 1 (fun x => unit_clamp_abs _).

    Lemma distribution_le_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
        : distribution_function Q a ≤ expectation Q (ramp a b).
    Proof.
      pose proof (integrable_prind Q (ray_le a) (borel_ray_le a)).
      refine (Rle_rewrite_l (expectation_rind Q (ray_le a) (borel_ray_le a)) _).
      exact (expectation_mono Q _ _ (rind_le_ramp a b hab)).
    Qed.

    Lemma ramp_le_distribution `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
        : expectation Q (ramp a b) ≤ distribution_function Q b.
    Proof.
      pose proof (integrable_prind Q (ray_le b) (borel_ray_le b)).
      refine (Rle_rewrite_r (expectation_rind Q (ray_le b) (borel_ray_le b)) _).
      exact (expectation_mono Q _ _ (ramp_le_rind a b hab)).
    Qed.

  End Ramps.

  (** * 2. Distribution functions at continuity points *)

  Theorem weak_conv_distribution `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : nat -> (R -> HProp) -> R)
    `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (w : weak_conv Q Q0) (t : R) (ct : continuity_pt (distribution_function Q0) t)
    : Un_cv (fun n => distribution_function (Q n) t) (distribution_function Q0 t).
  Proof.
    intros eps pe.
    assert (pe2 : 0 < eps / 2) by linarith.
    refine (Trunc_rec _ (continuity_pt_full _ t ct (eps / 2) pe2)). intros [d [pd hd]].
    assert (ps : 0 < d / 2) by linarith.
    set (s := d / 2) in *.
    assert (hup : Rdist (distribution_function Q0 (t + s)) (distribution_function Q0 t) < eps / 2).
    { apply hd. apply Rdist_lt_of_bounds; unfold s; linarith. }
    assert (hlo : Rdist (distribution_function Q0 (t - s)) (distribution_function Q0 t) < eps / 2).
    { apply hd. apply Rdist_lt_of_bounds; unfold s; linarith. }
    destruct (Rdist_lt_bounds _ _ _ hup). destruct (Rdist_lt_bounds _ _ _ hlo).
    assert (hts : t < t + s) by linarith. assert (hst : t - s < t) by linarith.
    refine (Trunc_rec _ (w (ramp t (t + s)) (continuity_pt_ramp _ _) 1 (fun x => unit_clamp_abs _) (eps / 2) pe2)).
    intros [N1 h1].
    refine (Trunc_rec _ (w (ramp (t - s) t) (continuity_pt_ramp _ _) 1 (fun x => unit_clamp_abs _) (eps / 2) pe2)).
    intros [N2 h2].
    refine (tr (nat_max N1 N2; fun n hn => _)).
    destruct (Rdist_lt_bounds _ _ _ (h1 n (leq_trans (leq_nat_max_l N1 N2) hn))).
    destruct (Rdist_lt_bounds _ _ _ (h2 n (leq_trans (leq_nat_max_r N1 N2) hn))).
    pose proof (distribution_le_ramp (Q n) t (t + s) hts).
    pose proof (ramp_le_distribution Q0 t (t + s) hts).
    pose proof (distribution_le_ramp Q0 (t - s) t hst).
    pose proof (ramp_le_distribution (Q n) (t - s) t hst).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  Corollary converges_in_distribution_cdf `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    `{!IsProbabilityMeasure P} (f : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    (f0 : X -> R) `{!IsMeasurableMap f0} (w : converges_in_distribution P f f0) (t : R)
    (ct : continuity_pt (distribution_function (law P f0)) t)
    : Un_cv (fun n => P (fun x => Build_HProp (f n x ≤ t))) (P (fun x => Build_HProp (f0 x ≤ t))).
  Proof. exact (weak_conv_distribution (fun n => law P (f n)) (law P f0) w t ct). Qed.

End WeakDistribution.

(** * 3. Examples *)

Example ramp_left_unit `{lem : ExcludedMiddle} `{ua : Univalence} : ramp 0 1 (- (1 : R)) = 1.
Proof. apply (ramp_left 0 1 Rlt_0_1). linarith. Qed.
