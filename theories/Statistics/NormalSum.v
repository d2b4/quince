(** The sum of independent normals is normal ([normal_add]): if [Z₁]
    has the law [N(m₁, s₁²)] and an independent [Z₂] has the law
    [N(m₂, s₂²)], then [Z₁ + Z₂] has the distribution function of
    [N(m₁ + m₂, s₁² + s₂²)].

    The characteristic function of [N(m, s²)] is
    [e^{itm} e^{-s²t²/2}] ([char_fn_normal_affine]): by
    Probability/NormalAffine, [E_{N(m, s²)} cos (t x)] is
    [E_{N(0, 1)} cos (t m + s t y)], which the addition formula splits
    into Statistics/CharFnNormal's [char_fn_normal] at [s t]. The
    characteristic function of the sum is the product
    ([char_fn_add]), which is that of [N(m₁ + m₂, s₁² + s₂²)] by the
    addition formulas and [e^{a + b} = e^a e^b], and Lévy's uniqueness
    theorem ([levy_uniqueness]) turns equal characteristic functions
    into equal distribution functions.

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Table 1.1, p. 59, for the statement, there by
    characteristic functions or convolution.

    Contents:
    1. The characteristic function of [N(m, s²)]
    2. Sums of independent normals
    3. Examples

    Layer: Statistics.
    Dependencies: Statistics LevyUniqueness, CharFnNormal,
    CharacteristicFunction; Probability NormalAffine, DensityMeasure,
    NormalDensity, Density, DistributionFunction, Independence,
    LebesgueExpectation, RandomVariable, ProbabilityMeasure; Measure
    MeasurableReal, Borel, MeasurableMap, SigmaAlgebra; Analysis
    TrigIdentities, TrigBounds, TrigSeries, Complex, Exp, Sqrt; Reals
    Axioms, Derived, Ring, Order, Inequalities; Hierarchy Operations,
    Notations, Projective; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Analysis Require Import Exp Sqrt Complex TrigSeries TrigIdentities TrigBounds.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  Independence DistributionFunction Density NormalDensity DensityMeasure NormalAffine.
From Quince.Statistics Require Import CharacteristicFunction CharFnNormal LevyUniqueness.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section NormalSum.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  #[local] Instance measurable_normal (m s : R) (hs : 0 < s)
    : IsMeasurableMap (dens (normal_density m s hs))
    := @borel_continuous_R _ _ (iscontinuous_of_pt _ (continuity_normal m s hs)).

  Local Notation N := (dprob (normal_density 0 1 Rlt_0_1)).

  (** * 1. The characteristic function of [N(m, s²)] *)

  (** [e^{-s²t²/2}], the modulus of the characteristic function. *)
  Definition normal_damp (s t : R) : R := exp (- (s * t * (s * t) / 2)).

  Example normal_damp_at (s t : R) : normal_damp s t = exp (- (s * t * (s * t) / 2)) := idpath.

  Theorem char_fn_normal_affine (m s : R) (hs : 0 < s) (t : R)
    : char_fn (dprob (normal_density m s hs)) t
      = Build_C (cos (t * m) * normal_damp s t) (sin (t * m) * normal_damp s t).
  Proof.
    pose proof (char_fn_normal (s * t)) as cn.
    assert (c1 : expectation N (fun x => cos (s * t * x)) = normal_damp s t) by exact (ap Re cn).
    assert (s1 : expectation N (fun x => sin (s * t * x)) = 0) by exact (ap Im cn).
    pose proof (measurable_cos_scale (s * t)) as mc. pose proof (measurable_sin_scale (s * t)) as ms.
    pose proof (integrable_scal_bounded N (cos (t * m)) (fun x => cos (s * t * x))
                  (fun x => cos_abs_le _)) as ic.
    pose proof (integrable_scal_bounded N (sin (t * m)) (fun x => cos (s * t * x))
                  (fun x => cos_abs_le _)) as ic'.
    pose proof (integrable_scal_bounded N (- sin (t * m)) (fun x => sin (s * t * x))
                  (fun x => sin_abs_le _)) as is.
    pose proof (integrable_scal_bounded N (cos (t * m)) (fun x => sin (s * t * x))
                  (fun x => sin_abs_le _)) as is'.
    (** [t (m + s y) = t m + (s t) y]. *)
    assert (z : forall y, t * (m + s * y) = t * m + s * t * y) by (intro y; ring_paths).
    unfold char_fn. apply path_C; cbn [Re Im].
    - rewrite (expectation_normal_affine m s hs (fun x => cos (t * x))
                 (IsMeasurableMap0 := measurable_cos_scale t)).
      assert (e : (fun y => cos (t * (m + s * y)))
                  = (fun y => cos (t * m) * cos (s * t * y) + - sin (t * m) * sin (s * t * y))).
      { apply path_forall; intro y. rewrite z, (snd (sin_cos_plus _ _)). ring_paths. }
      rewrite e, (expectation_plus N _ _ (IsIntegrable0 := ic) (IsIntegrable1 := is)),
        (expectation_scal N (cos (t * m)) _), (expectation_scal N (- sin (t * m)) _), c1, s1.
      ring_paths.
    - rewrite (expectation_normal_affine m s hs (fun x => sin (t * x))
                 (IsMeasurableMap0 := measurable_sin_scale t)).
      assert (e : (fun y => sin (t * (m + s * y)))
                  = (fun y => sin (t * m) * cos (s * t * y) + cos (t * m) * sin (s * t * y))).
      { apply path_forall; intro y. rewrite z. exact (fst (sin_cos_plus _ _)). }
      rewrite e, (expectation_plus N _ _ (IsIntegrable0 := ic') (IsIntegrable1 := is')),
        (expectation_scal N (sin (t * m)) _), (expectation_scal N (cos (t * m)) _), c1, s1.
      ring_paths.
  Qed.

  (** [e^{-s₁²t²/2} e^{-s₂²t²/2} = e^{-(s₁² + s₂²)t²/2}]. *)
  Lemma normal_damp_mult (s1 s2 t : R)
    : normal_damp s1 t * normal_damp s2 t = normal_damp (sqrt (s1 * s1 + s2 * s2)) t.
  Proof.
    unfold normal_damp. rewrite <- exp_plus. apply ap.
    assert (q : 0 ≤ s1 * s1 + s2 * s2) by exact (Rplus_le_0_compat _ _ (Rle_0_sqr s1) (Rle_0_sqr s2)).
    assert (e : sqrt (s1 * s1 + s2 * s2) * t * (sqrt (s1 * s1 + s2 * s2) * t)
                = sqrt (s1 * s1 + s2 * s2) * sqrt (s1 * s1 + s2 * s2) * (t * t)) by ring_paths.
    rewrite e, (sqrt_sqrt _ q). ring_paths.
  Qed.

  (** * 2. Sums of independent normals *)

  Theorem normal_add {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    `{!IsProbabilityMeasure P} (Z1 Z2 : X -> R) `{!IsMeasurableMap Z1} `{!IsMeasurableMap Z2}
    (hi : IndependentRV P Z1 Z2) (m1 m2 s1 s2 : R) (h1 : 0 < s1) (h2 : 0 < s2)
    (l1 : law P Z1 = dprob (normal_density m1 s1 h1))
    (l2 : law P Z2 = dprob (normal_density m2 s2 h2))
    (h12 : 0 < sqrt (s1 * s1 + s2 * s2)) (t : R)
    : distribution_function (law P (fun x => Z1 x + Z2 x)) t
      = distribution_function (dprob (normal_density (m1 + m2) (sqrt (s1 * s1 + s2 * s2)) h12)) t.
  Proof.
    apply levy_uniqueness.
    1: exact (isprobabilitymeasure_law P _).
    1: exact _.
    intro u. rewrite (char_fn_add P Z1 Z2 hi u), l1, l2, !char_fn_normal_affine.
    rewrite <- (normal_damp_mult s1 s2 u).
    assert (z : u * (m1 + m2) = u * m1 + u * m2) by ring_paths.
    apply path_C; cbn; rewrite z.
    - rewrite (snd (sin_cos_plus _ _)). ring_paths.
    - rewrite (fst (sin_cos_plus _ _)). ring_paths.
  Qed.

  (** * 3. Examples *)

  (** At [t = 0] the damping factor is [1], as [φ(0) = 1]. *)
  Example normal_damp_0 (s : R) : normal_damp s 0 = 1.
  Proof.
    unfold normal_damp. assert (e : - (s * 0 * (s * 0) / 2) = 0) by ring_paths.
    rewrite e. exact exp_0.
  Qed.

End NormalSum.
