(** Smooth tests suffice for weak convergence, and the central limit
    theorem in law. If [E h] under laws [Q n] on the reals converges to
    [E h] under [Q0] for every bounded [h] with a bounded derivative
    ([smooth_weak]), then [Q n] converges weakly to [Q0]
    ([weak_conv_of_smooth]). CentralLimit proves its limit for exactly
    such tests, so the normalised sums converge weakly to the standard
    normal law ([central_limit_weak]).

    The proof brackets distribution functions as WeakDistribution
    does, with SmoothRamp's continuously differentiable ramps in place
    of Ramp's piecewise-linear ones: [smooth_ramp t (t + s)] lies above
    the indicator of [(-∞, t]] and [smooth_ramp (t - s) t] below it, so
    the distribution functions converge at each continuity point of the
    limit's, and WeakConverse's [distribution_weak_conv] gives weak
    convergence. For the central limit theorem, SteinSolution's
    [normal_expectation_exists] supplies each test's normal expectation
    as an improper integral, which DensityMeasure's [expectation_density]
    identifies with the expectation under [dprob].

    Original over WeakConverse, SmoothRamp and CentralLimit; the bridge
    is step 6 of the delta method's route in the repository's hints for
    section 22. Avigad, Hölzl and Serafin, A formally verified proof of
    the central limit theorem, arXiv 1405.7012v3, section 4.1 (pages 24
    and 25), for the Portmanteau statement that distribution functions
    converging at continuity points characterise weak convergence.

    Contents:
    1. Smooth tests
    2. Smooth ramps against the distribution function
    3. Weak convergence from smooth tests
    4. The central limit theorem in law
    5. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity Derivatives.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  DistributionFunction WeakConvergence WeakConverse SmoothRamp Independence Density
  NormalDensity DensityMeasure SteinSolution SteinStep CentralLimit.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SmoothWeak.


  (** * 1. Smooth tests *)

  (** [E h] converges for every bounded [h] with a bounded derivative. *)
  Definition smooth_weak `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : nat -> (R -> HProp) -> R) (Q0 : (R -> HProp) -> R) : Type
    := forall h h' : R -> R, (forall x, derivable_pt_lim h x (h' x))
       -> forall Hb Hd : R, (forall x, Rabs (h x) ≤ Hb) -> (forall x, Rabs (h' x) ≤ Hd)
       -> Un_cv (fun n => expectation (Q n) h) (expectation Q0 h).

  Lemma smooth_weak_of_weak_conv `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : nat -> (R -> HProp) -> R) (Q0 : (R -> HProp) -> R)
    (w : weak_conv Q Q0) : smooth_weak Q Q0.
  Proof.
    intros h h' hd Hb Hd hb _.
    exact (w h (fun x => derivable_continuous_pt _ x _ (hd x)) Hb hb).
  Qed.

  (** * 2. Smooth ramps against the distribution function *)

  Section Ramps.

    Context (Q : (R -> HProp) -> R) (a b : R) (hab : a < b).

    #[local] Instance measurable_smooth_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
        : IsMeasurableMap (smooth_ramp a b)
      := measurable_continuous_R (smooth_ramp a b) (continuity_pt_smooth_ramp a b hab).

    #[local] Instance integrable_smooth_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
        : IsIntegrable (pmeasure Q) (smooth_ramp a b)
      := integrable_bounded Q (smooth_ramp a b) 1 (smooth_ramp_abs a b).

    Lemma distribution_le_smooth_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
      : distribution_function Q a ≤ expectation Q (smooth_ramp a b).
    Proof.
      pose proof (integrable_prind Q (ray_le a) (borel_ray_le a)).
      refine (Rle_rewrite_l (expectation_rind Q (ray_le a) (borel_ray_le a)) _).
      exact (expectation_mono Q _ _ (rind_le_smooth_ramp a b hab)).
    Qed.

    Lemma smooth_ramp_le_distribution `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
      : expectation Q (smooth_ramp a b) ≤ distribution_function Q b.
    Proof.
      pose proof (integrable_prind Q (ray_le b) (borel_ray_le b)).
      refine (Rle_rewrite_r (expectation_rind Q (ray_le b) (borel_ray_le b)) _).
      exact (expectation_mono Q _ _ (smooth_ramp_le_rind a b hab)).
    Qed.

  End Ramps.

  (** * 3. Weak convergence from smooth tests *)

  Theorem weak_conv_of_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : nat -> (R -> HProp) -> R)
    `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (sw : smooth_weak Q Q0)
    : weak_conv Q Q0.
  Proof.
    apply (distribution_weak_conv Q Q0). intros t ct eps pe.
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
    refine (Trunc_rec _ (sw _ _ (derivable_smooth_ramp t (t + s) hts) 1 _ (smooth_ramp_abs _ _)
                           (smooth_ramp_deriv_bound t (t + s) hts) (eps / 2) pe2)).
    intros [N1 h1].
    refine (Trunc_rec _ (sw _ _ (derivable_smooth_ramp (t - s) t hst) 1 _ (smooth_ramp_abs _ _)
                           (smooth_ramp_deriv_bound (t - s) t hst) (eps / 2) pe2)).
    intros [N2 h2].
    refine (tr (nat_max N1 N2; fun n hn => _)).
    destruct (Rdist_lt_bounds _ _ _ (h1 n (leq_trans (leq_nat_max_l N1 N2) hn))).
    destruct (Rdist_lt_bounds _ _ _ (h2 n (leq_trans (leq_nat_max_r N1 N2) hn))).
    pose proof (distribution_le_smooth_ramp (Q n) t (t + s) hts).
    pose proof (smooth_ramp_le_distribution Q0 t (t + s) hts).
    pose proof (distribution_le_smooth_ramp Q0 (t - s) t hst).
    pose proof (smooth_ramp_le_distribution (Q n) (t - s) t hst).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

End SmoothWeak.

(** * 4. The central limit theorem in law *)

Section CentralLimitWeak.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
    (beta : R).

  #[local] Instance measurable_std_normal_density `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasurableMap (dens (normal_density 0 1 Rlt_0_1))
    := measurable_continuous_R _ (continuity_normal 0 1 Rlt_0_1).

  #[local] Instance measurable_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (hm : forall k, IsMeasurableMap (f k)) (m : nat) : IsMeasurableMap (normalized_sum f m)
    := measurable_normalized f hm m.

  (** The normalised sums converge in law to the standard normal. *)
  Theorem central_limit_weak `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hi : IndependentRVSeq P f) (hint1 : forall k, IsIntegrable (pmeasure P) (f k))
      (hint2 : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hint3 : forall k, IsIntegrable (pmeasure P) (fun x => Rabs (f k x) * (f k x * f k x)))
      (hmean : forall k, expectation P (f k) = 0)
      (hvar : forall k, expectation P (fun x => f k x * f k x) = 1)
      (hbeta : forall k, expectation P (fun x => Rabs (f k x) * (f k x * f k x)) ≤ beta)
    : weak_conv (fun m => law P (normalized_sum f (S m))) (dprob (normal_density 0 1 Rlt_0_1)).
  Proof.
    refine (weak_conv_of_smooth _ _ _). intros h h' hd Hb Hd hb hb1.
    pose proof (fun x => derivable_continuous_pt _ x _ (hd x)) as hc.
    destruct (normal_expectation_exists h Hb hc hb) as [c hN].
    pose proof (measurable_continuous_R h hc).
    rewrite (expectation_density _ h (gi := integrable_bounded _ h Hb hb) c hN).
    assert (e : (fun m => expectation (law P (normalized_sum f (S m))) h)
                = (fun m => expectation P (fun x => h (normalized_sum f (S m) x)))).
    { apply path_forall. intro m. exact (expectation_law P _ h). }
    rewrite e.
    exact (central_limit (HasTrChoice0 := HasTrChoice0) P f hm hi beta hint1 hint2 hint3 hmean hvar hbeta h h' hd Hb Hd hb hb1 c hN).
  Qed.

End CentralLimitWeak.

(** * 5. Examples *)

Example smooth_weak_const `{lem : ExcludedMiddle} `{ua : Univalence} (Q0 : (R -> HProp) -> R)
  `{!IsProbabilityMeasure Q0} : smooth_weak (fun _ => Q0) Q0.
Proof. exact (smooth_weak_of_weak_conv _ _ (weak_conv_const Q0)). Qed.
