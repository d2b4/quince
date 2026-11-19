(** The expectation of a random variable as a Lebesgue integral. A
    probability measure [P] read in [[0, ∞]] is a measure, [pmeasure P],
    and the expectation of [f] is its integral against it. On integrable
    random variables the expectation is linear and monotone; the
    expectation of a constant is that constant and of the indicator of an
    event its probability. The law of a random variable [f], read in
    [[0, ∞]], is the image of [pmeasure P] along [f], so by the change of
    variables the expectation of [g ∘ f] is the expectation of [g] under
    the law of [f]; in particular [E f] is the mean of its law.

    Original; Folland, *Real Analysis*, section 10.1, and Durrett,
    *Probability: Theory and Examples*, 5th edition, Theorem 1.6.9
    (p. 32, the change of variables formula), for the statements. Of
    Theorem 1.6.9 this file has the case [S = R] of a real random
    variable, as an equation of real expectations for measurable [g].
    Measure/ChangeOfVariables has any measurable codomain
    ([integral_pushforward]) and the case [g ≥ 0] in [[0, ∞]]
    ([lintegral_pushforward]).

    Contents:
    1. The expectation
    2. Linearity and monotonicity
    3. Constants and indicators
    4. The expectation by the law

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel FiniteMeasure Pushforward
  ExtendedReal ExtendedSeries Measure MeasurableReal Integral IntegralScaling Integrable
  IntegralLinear IndicatorReal ChangeOfVariables.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable.
From Quince.Reals Require Import Positivity.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The expectation *)

Definition pmeasure `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (P : (X -> HProp) -> R) : (X -> HProp) -> ennreal
  := fun U => of_real (P U).

Example pmeasure_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (P : (X -> HProp) -> R) (U : X -> HProp)
  : pmeasure P U = of_real (P U) := idpath.

Global Instance ismeasure_pmeasure `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P}
  : IsMeasure (pmeasure P)
  := ismeasure_of_finite P.

Definition expectation `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) : R
  := integral (pmeasure P) f.

Example expectation_at `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R)
  : expectation P f = integral (fun U => of_real (P U)) f := idpath.

Section Expectation.

  (** * 2. Linearity and monotonicity *)

  Theorem expectation_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f g : X -> R) `{!IsIntegrable (pmeasure P) f}
    `{!IsIntegrable (pmeasure P) g}
    : expectation P (fun x => f x + g x) = expectation P f + expectation P g.
  Proof. exact (integral_plus (pmeasure P) f g). Qed.

  Theorem expectation_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (c : R) (f : X -> R) `{!IsMeasurableMap f}
    : expectation P (fun x => c * f x) = c * expectation P f.
  Proof. exact (integral_scal (pmeasure P) c f). Qed.

  Theorem expectation_opp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : X -> R)
    : expectation P (fun x => - f x) = - expectation P f.
  Proof. exact (integral_opp (pmeasure P) f). Qed.

  Theorem expectation_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f g : X -> R) `{!IsIntegrable (pmeasure P) f}
    `{!IsIntegrable (pmeasure P) g} (h : forall x, f x ≤ g x)
    : expectation P f ≤ expectation P g.
  Proof. exact (integral_mono (pmeasure P) f g h). Qed.

  Theorem expectation_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) (h : forall x, 0 ≤ f x) : 0 ≤ expectation P f.
  Proof. exact (integral_nonneg (pmeasure P) f h). Qed.

  Theorem expectation_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) `{!IsIntegrable (pmeasure P) f}
    : Rabs (expectation P f) ≤ expectation P (fun x => Rabs (f x)).
  Proof. exact (integral_abs_le (pmeasure P) f). Qed.

  (** [|E Y - E Z| ≤ E D] when [|Y - Z| ≤ D] pointwise. *)
  Lemma expectation_dist_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (Y Z D : X -> R) `{!IsIntegrable (pmeasure P) Y}
    `{!IsIntegrable (pmeasure P) Z} `{!IsIntegrable (pmeasure P) D}
    (h : forall x, Rabs (Y x - Z x) ≤ D x)
    : Rabs (expectation P Y - expectation P Z) ≤ expectation P D.
  Proof.
    pose proof (integrable_opp (pmeasure P) Z).
    pose proof (integrable_plus (pmeasure P) Y (fun x => - Z x)) as i1.
    pose proof (integrable_abs (pmeasure P) (fun x => Y x + - Z x)).
    assert (e : expectation P Y - expectation P Z = expectation P (fun x => Y x + - Z x)).
    { rewrite (expectation_plus P Y (fun x => - Z x)), (expectation_opp P Z). reflexivity. }
    rewrite e. refine (Rle_trans _ _ _ (expectation_abs_le P _) _).
    exact (expectation_mono P _ _ h).
  Qed.

  (** * 3. Constants and indicators *)

  Lemma integrable_prind `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (A : X -> HProp) (mA : is_measurable A)
    : IsIntegrable (pmeasure P) (rind A).
  Proof. exact (integrable_rind (pmeasure P) A mA (of_real_ne_infty _)). Qed.

  Theorem expectation_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (A : X -> HProp) (mA : is_measurable A)
    : expectation P (rind A) = P A.
  Proof.
    unfold expectation. rewrite (integral_rind (pmeasure P) A mA).
    exact (to_real_of_real _ (measure_nonneg A mA)).
  Qed.

  Lemma const_rind_top `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (c : R) : (fun x : X => c * rind ⊤ x) = (fun _ => c).
  Proof.
    apply path_forall. intros x. rewrite (rind_in ⊤ x tt). cring_paths.
  Qed.

  Global Instance integrable_const `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (c : R) : IsIntegrable (pmeasure P) (fun _ : X => c).
  Proof.
    pose proof (integrable_prind P ⊤ measurable_top).
    exact (transport (IsIntegrable (pmeasure P)) (const_rind_top c)
             (integrable_scal _ c (rind ⊤))).
  Qed.

  (** A bounded measurable function is integrable: Measure/IndicatorReal's
      [integrable_bounded_finite] at [pmeasure P]. *)
  Lemma integrable_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) `{!IsMeasurableMap f} (c : R) (h : forall x, Rabs (f x) ≤ c)
    : IsIntegrable (pmeasure P) f.
  Proof. exact (integrable_bounded_finite (pmeasure P) (of_real_ne_infty _) f c h). Qed.

  Theorem expectation_const `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (c : R) : expectation P (fun _ : X => c) = c.
  Proof.
    pose proof (measurable_rind (X := X) ⊤ measurable_top).
    rewrite <- (const_rind_top c), (expectation_scal P c (rind ⊤)),
      (expectation_rind P ⊤ measurable_top), probability_top.
    cring_paths.
  Qed.

End Expectation.

(** [apply] leaves the instance [IsProbabilityMeasure P] as a goal. *)
#[export] Hint Extern 1 (le zero (expectation _ _)) =>
  apply expectation_nonneg; [exact _ | intro; cbn beta; positivity] : positivity.

Example positivity_expectation `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{IsSigmaAlgebra X}
  (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (f : X -> R)
  : 0 ≤ expectation P (fun x => f x * f x).
Proof. positivity. Qed.

(** * 4. The expectation by the law *)

Section Law.

  (** The law of [f], read in [[0, ∞]], is the image of [pmeasure P]. *)
  Example pmeasure_law `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (P : (X -> HProp) -> R) (f : X -> R)
      : pmeasure (law P f) = epushforward f (pmeasure P) := idpath.

  Theorem expectation_law `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} (g : R -> R) `{!IsMeasurableMap g}
    : expectation (law P f) g = expectation P (fun x => g (f x)).
  Proof. exact (integral_pushforward f (pmeasure P) g). Qed.

  Corollary expectation_by_law `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} : expectation P f = expectation (law P f) idmap.
  Proof. exact (expectation_law P f idmap)^. Qed.

  Lemma integrable_law `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} (g : R -> R) `{!IsMeasurableMap g}
    `{!IsIntegrable (pmeasure P) (fun x => g (f x))}
    : IsIntegrable (pmeasure (law P f)) g.
  Proof. exact (integrable_pushforward f (pmeasure P) g). Qed.

  Lemma integrable_of_law `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} (g : R -> R) `{!IsIntegrable (pmeasure (law P f)) g}
    : IsIntegrable (pmeasure P) (fun x => g (f x)).
  Proof. exact (integrable_of_pushforward f (pmeasure P) g). Qed.

End Law.
