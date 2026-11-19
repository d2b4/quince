(** Markov's and Chebyshev's inequalities for the expectation. For
    non-negative integrable [f] and an event [E] on which
    [t ≤ f], [t P(E) ≤ E f], since [t 1_E ≤ f]. The variance of [f] is the
    expectation of [(f - E f)²]; when [f²] is integrable so is [f], and
    the variance is [E f² - (E f)²]. Markov's inequality for
    [(f - E f)²] on the event [t ≤ |f - E f|] is Chebyshev's inequality
    [t² P(|f - E f| ≥ t) ≤ Var f].

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of January 11, 2019), sections 1.6 and 2.2, for the
    statements. [markov] is the outer inequality of Theorem 1.6.4
    (p. 29), [i_A P(X ∈ A) ≤ E φ(X)], for the variable [f] itself, any
    event on which [t ≤ f] in place of [X ∈ A], and [f] integrable,
    which Durrett does not ask; its middle term [E (φ(X); X ∈ A)] is not
    stated. [chebyshev] is (1.6.1) (p. 30) for [f - E f]. The
    finite-space versions are Markov.

    Contents:
    1. Markov's inequality
    2. Variance and Chebyshev's inequality

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  Measure MeasurableReal Integrable IntegralLinear IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Definition variance `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) : R
  := expectation P (fun x => (f x - expectation P f) * (f x - expectation P f)).

Example variance_at `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R)
  : variance P f = expectation P (fun x => (f x - expectation P f) * (f x - expectation P f))
  := idpath.

Section Markov.

  (** * 1. Markov's inequality *)

  Definition ge_event `{ua : Univalence}
      {X : Type} (f : X -> R) (t : R) : X -> HProp := fun x => Build_HProp (t ≤ f x).

  Example ge_event_at `{ua : Univalence}
      {X : Type} (f : X -> R) (t : R) (x : X) : ge_event f t x = Build_HProp (t ≤ f x)
    := idpath.

  Lemma measurable_ge_event `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (f : X -> R) `{!IsMeasurableMap f} (t : R)
    : is_measurable (ge_event f t).
  Proof.
    refine (measurable_complement_of _ _ (measurable_real_lt f t) (fun x => (_, _))).
    - intros p q. exact (Rlt_not_le _ _ q p).
    - intros n. destruct (Rle_lt_dec t (f x)) as [l | l]; [exact l | destruct (n l)].
  Qed.

  Theorem markov `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) `{!IsIntegrable (pmeasure P) f} (hf : forall x, 0 ≤ f x)
    (E : X -> HProp) (mE : is_measurable E) (t : R) (hE : forall x, E x -> t ≤ f x)
    : t * P E ≤ expectation P f.
  Proof.
    pose proof (integrable_prind P E mE). pose proof (measurable_rind E mE).
    rewrite <- (expectation_rind P E mE), <- (expectation_scal P t (rind E)).
    refine (expectation_mono P _ _ _). intros x.
    destruct (LEM (E x) _) as [e | n].
    - rewrite (rind_in E x e). assert (z : t * 1 = t) by cring_paths. rewrite z. exact (hE x e).
    - rewrite (rind_out E x n). assert (z : t * 0 = 0) by cring_paths.
      rewrite z. exact (hf x).
  Qed.

  (** * 2. Variance and Chebyshev's inequality *)

  Lemma abs_le_one_plus_square `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) : Rabs y ≤ 1 + y * y.
  Proof.
    pose proof (Rabs_pos y) as p.
    assert (sq : Rabs y * Rabs y = y * y).
    { rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr y)). }
    destruct (Rle_lt_dec (Rabs y) 1) as [l | l].
    - pose proof (Rle_0_sqr y). linarith.
    - pose proof (Rmult_le_compat_l _ _ _ p (Rlt_le_incl _ _ l)) as q.
      assert (z : Rabs y * 1 = Rabs y) by cring_paths. rewrite z, sq in q.
      pose proof Rlt_0_1. linarith.
  Qed.

  Lemma integrable_of_square `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R) `{!IsMeasurableMap f}
    `{!IsIntegrable (pmeasure P) (fun x => f x * f x)}
    : IsIntegrable (pmeasure P) f.
  Proof.
    refine (integrable_dominated (pmeasure P) f (fun x => 1 + f x * f x) _). intros x.
    refine (Rle_trans _ _ _ (abs_le_one_plus_square (f x)) (Rle_abs _)).
  Qed.

  (** [(f - m)²] as a combination of [f²], [f] and a constant. *)
  Lemma square_shift `{ua : Univalence} {X : Type} (f : X -> R) (m : R)
    : (fun x => (f x - m) * (f x - m))
      = (fun x => (f x * f x + (- (m + m)) * f x) + m * m).
  Proof. apply path_forall. intros x. cring_paths. Qed.

  Lemma integrable_square_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R) `{!IsMeasurableMap f}
    `{!IsIntegrable (pmeasure P) (fun x => f x * f x)} (m : R)
    : IsIntegrable (pmeasure P) (fun x => (f x - m) * (f x - m)).
  Proof.
    pose proof (integrable_of_square P f). rewrite square_shift. exact _.
  Qed.

  Theorem variance_formula `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R) `{!IsMeasurableMap f}
    `{!IsIntegrable (pmeasure P) (fun x => f x * f x)}
    : variance P f = expectation P (fun x => f x * f x) - expectation P f * expectation P f.
  Proof.
    pose proof (integrable_of_square P f). unfold variance. rewrite square_shift.
    rewrite (expectation_plus P (fun x => f x * f x + (- (expectation P f + expectation P f)) * f x)),
      (expectation_plus P (fun x => f x * f x)), (expectation_scal P _ f), expectation_const.
    1: cring_paths. all: exact _.
  Qed.

  Theorem chebyshev `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R) `{!IsMeasurableMap f}
    `{!IsIntegrable (pmeasure P) (fun x => f x * f x)} (t : R) (ht : 0 < t)
    : t * t * P (ge_event (fun x => Rabs (f x - expectation P f)) t) ≤ variance P f.
  Proof.
    pose proof (integrable_square_shift P f (expectation P f)).
    refine (markov P _ (fun x => Rle_0_sqr _) _ (measurable_ge_event _ t) (t * t) _).
    intros x e. cbn in e.
    assert (sq : Rabs (f x - expectation P f) * Rabs (f x - expectation P f)
                 = (f x - expectation P f) * (f x - expectation P f)).
    { rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr _)). }
    rewrite <- sq.
    exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ ht) e)
             (Rmult_le_compat_l _ _ _ (Rabs_pos _) e)).
  Qed.

End Markov.
