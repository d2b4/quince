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

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The expectation *)

Definition pmeasure {X : Type} (P : (X -> HProp) -> R) : (X -> HProp) -> ennreal
  := fun U => of_real (P U).

Example pmeasure_at {X : Type} (P : (X -> HProp) -> R) (U : X -> HProp)
  : pmeasure P U = of_real (P U) := idpath.

Global Instance ismeasure_pmeasure {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P}
  : IsMeasure (pmeasure P)
  := ismeasure_of_finite P.

Definition expectation {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) : R
  := integral (pmeasure P) f.

Example expectation_at {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R)
  : expectation P f = integral (fun U => of_real (P U)) f := idpath.

Section Expectation.

  Context {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** * 2. Linearity and monotonicity *)

  Theorem expectation_plus (f g : X -> R) `{!IsIntegrable (pmeasure P) f}
    `{!IsIntegrable (pmeasure P) g}
    : expectation P (fun x => f x + g x) = expectation P f + expectation P g.
  Proof. exact (integral_plus (pmeasure P) f g). Qed.

  Theorem expectation_scal (c : R) (f : X -> R) `{!IsMeasurableMap f}
    : expectation P (fun x => c * f x) = c * expectation P f.
  Proof. exact (integral_scal (pmeasure P) c f). Qed.

  Theorem expectation_opp (f : X -> R)
    : expectation P (fun x => - f x) = - expectation P f.
  Proof. exact (integral_opp (pmeasure P) f). Qed.

  Theorem expectation_mono (f g : X -> R) `{!IsIntegrable (pmeasure P) f}
    `{!IsIntegrable (pmeasure P) g} (h : forall x, f x ≤ g x)
    : expectation P f ≤ expectation P g.
  Proof. exact (integral_mono (pmeasure P) f g h). Qed.

  Theorem expectation_nonneg (f : X -> R) (h : forall x, 0 ≤ f x) : 0 ≤ expectation P f.
  Proof. exact (integral_nonneg (pmeasure P) f h). Qed.

  Theorem expectation_abs_le (f : X -> R) `{!IsIntegrable (pmeasure P) f}
    : Rabs (expectation P f) ≤ expectation P (fun x => Rabs (f x)).
  Proof. exact (integral_abs_le (pmeasure P) f). Qed.

  (** [|E Y - E Z| ≤ E D] when [|Y - Z| ≤ D] pointwise. *)
  Lemma expectation_dist_le (Y Z D : X -> R) `{!IsIntegrable (pmeasure P) Y}
    `{!IsIntegrable (pmeasure P) Z} `{!IsIntegrable (pmeasure P) D}
    (h : forall x, Rabs (Y x - Z x) ≤ D x)
    : Rabs (expectation P Y - expectation P Z) ≤ expectation P D.
  Proof.
    pose proof (integrable_opp (pmeasure P) Z).
    pose proof (integrable_plus (pmeasure P) Y (fun x => - Z x)) as i1.
    pose proof (integrable_abs (pmeasure P) (fun x => Y x + - Z x)).
    assert (e : expectation P Y - expectation P Z = expectation P (fun x => Y x + - Z x)).
    { rewrite (expectation_plus Y (fun x => - Z x)), (expectation_opp Z). reflexivity. }
    rewrite e. refine (Rle_trans _ _ _ (expectation_abs_le _) _).
    exact (expectation_mono _ _ h).
  Qed.

  (** * 3. Constants and indicators *)

  Lemma integrable_prind (A : X -> HProp) (mA : is_measurable A)
    : IsIntegrable (pmeasure P) (rind A).
  Proof. exact (integrable_rind (pmeasure P) A mA (of_real_ne_infty _)). Qed.

  Theorem expectation_rind (A : X -> HProp) (mA : is_measurable A)
    : expectation P (rind A) = P A.
  Proof.
    unfold expectation. rewrite (integral_rind (pmeasure P) A mA).
    exact (to_real_of_real _ (measure_nonneg A mA)).
  Qed.

  Lemma const_rind_top (c : R) : (fun x : X => c * rind ⊤ x) = (fun _ => c).
  Proof.
    apply path_forall. intros x. rewrite (rind_in ⊤ x tt). cring_paths.
  Qed.

  Global Instance integrable_const (c : R) : IsIntegrable (pmeasure P) (fun _ : X => c).
  Proof.
    pose proof (integrable_prind ⊤ measurable_top).
    exact (transport (IsIntegrable (pmeasure P)) (const_rind_top c)
             (integrable_scal _ c (rind ⊤))).
  Qed.

  (** A bounded measurable function is integrable: Measure/IndicatorReal's
      [integrable_bounded_finite] at [pmeasure P]. *)
  Lemma integrable_bounded (f : X -> R) `{!IsMeasurableMap f} (c : R) (h : forall x, Rabs (f x) ≤ c)
    : IsIntegrable (pmeasure P) f.
  Proof. exact (integrable_bounded_finite (pmeasure P) (of_real_ne_infty _) f c h). Qed.

  Theorem expectation_const (c : R) : expectation P (fun _ : X => c) = c.
  Proof.
    pose proof (measurable_rind (X := X) ⊤ measurable_top).
    rewrite <- (const_rind_top c), (expectation_scal c (rind ⊤)),
      (expectation_rind ⊤ measurable_top), probability_top.
    cring_paths.
  Qed.

End Expectation.

End Classical.

(** [apply] leaves the instance [IsProbabilityMeasure P] as a goal. *)
#[export] Hint Extern 1 (le zero (expectation _ _)) =>
  apply expectation_nonneg; [exact _ | intro; cbn beta; positivity] : positivity.

Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Example positivity_expectation {X : Type} `{IsSigmaAlgebra X}
  (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (f : X -> R)
  : 0 ≤ expectation P (fun x => f x * f x).
Proof. positivity. Qed.

(** * 4. The expectation by the law *)

Section Law.

  Context {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (f : X -> R) `{!IsMeasurableMap f}.

  (** The law of [f], read in [[0, ∞]], is the image of [pmeasure P]. *)
  Example pmeasure_law : pmeasure (law P f) = epushforward f (pmeasure P) := idpath.

  Theorem expectation_law (g : R -> R) `{!IsMeasurableMap g}
    : expectation (law P f) g = expectation P (fun x => g (f x)).
  Proof. exact (integral_pushforward f (pmeasure P) g). Qed.

  Corollary expectation_by_law : expectation P f = expectation (law P f) idmap.
  Proof. exact (expectation_law idmap)^. Qed.

  Lemma integrable_law (g : R -> R) `{!IsMeasurableMap g}
    `{!IsIntegrable (pmeasure P) (fun x => g (f x))}
    : IsIntegrable (pmeasure (law P f)) g.
  Proof. exact (integrable_pushforward f (pmeasure P) g). Qed.

  Lemma integrable_of_law (g : R -> R) `{!IsIntegrable (pmeasure (law P f)) g}
    : IsIntegrable (pmeasure P) (fun x => g (f x)).
  Proof. exact (integrable_of_pushforward f (pmeasure P) g). Qed.

End Law.

End Classical.
