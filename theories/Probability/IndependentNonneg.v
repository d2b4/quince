(** The expectation of a product of independent non-negative random
    variables. The simple approximants of a non-negative integrable [f]
    are values of representations (IndependentSimple), dominated by [f],
    so their expectations tend to [E f]. For independent non-negative
    integrable [f] and [g] the products of their approximants increase to
    [f g], so by monotone convergence the integral of [f g] is the limit
    of [E φₙ(f) E ψₙ(g)], that is [E f E g]: [f g] is integrable with
    [E (f g) = E f E g].

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of January 11, 2019), section 2.1, Theorem 2.1.12 (p. 48),
    for the statement: its particular case [E f(X) g(Y) = E f(X) E g(Y)]
    for non-negative [f(X)], [g(Y)] that are also integrable, where
    Durrett's non-negative case needs no integrability. Its first part,
    [E h(X, Y)] as a double integral against the two laws, is not
    stated.

    Contents:
    1. Approximants
    2. Products of non-negative random variables

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders
  HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries Measure MeasurableReal MeasurableExtended SimpleFunction
  SimpleApproximation
  SimpleIntegral SimpleStandard Integral IntegralAdditive IntegralScaling Integrable
  IntegralLinear IndicatorReal DominatedConvergence ExtendedIncreasing ExtendedToReal SimpleDense.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  LebesgueExpectation MarkovIntegral IndependentSimple.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Approximants *)

Section NonNeg.

  Lemma approx_product_inc `{lem : ExcludedMiddle} `{ua : Univalence} (y z : ennreal) (n : nat)
    : approx y n * approx z n ≤ approx y (S n) * approx z (S n).
  Proof.
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (approx_nonneg _ n) (approx_succ _ n)) _).
    exact (Rmult_le_compat_l _ _ _ (approx_nonneg _ (S n)) (approx_succ _ n)).
  Qed.

  Lemma approx_real_rep `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : merely {l : srep R & srep_measurable l
                           * (forall y, srep_rvalue l y = approx (of_real y) n)}%type.
  Proof.
    pose proof (measurable_of_real (X := R) (fun y => y)).
    pose proof (simple_srep (fun y => approx (of_real y) n)) as r. strip_truncations.
    destruct r as [l [ml el]]. refine (tr (l; (ml, fun y => _))).
    pose proof (el y) as q. rewrite srep_value_real in q.
    exact ((to_real_of_real _ (srep_rvalue_nonneg l y))^ @ ap to_real q
           @ to_real_of_real _ (approx_nonneg _ n)).
  Qed.

  Lemma measurable_approx_real `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (h : X -> R) `{!IsMeasurableMap h} (n : nat)
    : IsMeasurableMap (fun x => approx (of_real (h x)) n).
  Proof. exact (measurable_approx (fun x => of_real (h x)) n). Qed.

  Lemma integrable_approx_real `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      (h : X -> R) `{!IsIntegrable (pmeasure P) h}
    (hh : forall x, 0 ≤ h x) (n : nat)
    : IsIntegrable (pmeasure P) (fun x => approx (of_real (h x)) n).
  Proof.
    pose proof (measurable_approx_real h n).
    refine (integrable_dominated (pmeasure P) _ h _). intros x.
    rewrite (Rabs_pos_eq _ (approx_nonneg _ n)), (Rabs_pos_eq _ (hh x)).
    exact (approx_real_le _ (hh x) n).
  Qed.

  Lemma expectation_approx_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (h : X -> R) `{!IsIntegrable (pmeasure P) h}
    (hh : forall x, 0 ≤ h x)
    : Un_cv (fun n => expectation P (fun x => approx (of_real (h x)) n)) (expectation P h).
  Proof.
    refine (dominated_convergence (pmeasure P) (fun n x => approx (of_real (h x)) n)
              (fun n => measurable_approx_real h n) h (fun x => approx_real_cv (h x) (hh x)) h _).
    intros n x. rewrite (Rabs_pos_eq _ (approx_nonneg _ n)). exact (approx_real_le _ (hh x) n).
  Qed.

  (** * 2. Products of non-negative random variables *)

  Lemma integrable_approx_product `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} `{IsMeasurableMap1 : !IsMeasurableMap g} (n : nat)
    : IsIntegrable (pmeasure P)
        (fun x => approx (of_real (f x)) n * approx (of_real (g x)) n).
  Proof.
    pose proof (measurable_approx_real f n). pose proof (measurable_approx_real g n).
    split; [exact _ |].
    pose proof (approx_real_rep n) as r. revert r. apply Trunc_rec. intros [l [ml el]].
    pose proof (integrable_srep_product P f g l l ml ml).
    rewrite <- (path_forall _ _ (fun x => ap (fun t => of_real (Rabs t))
                                         (ap011 mult (el (f x)) (el (g x))))).
    exact (integrable_finite _).
  Qed.

  Lemma expectation_approx_product `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} `{IsMeasurableMap1 : !IsMeasurableMap g}
      (hfg : IndependentRV P f g) (n : nat)
    : expectation P (fun x => approx (of_real (f x)) n * approx (of_real (g x)) n)
      = expectation P (fun x => approx (of_real (f x)) n)
        * expectation P (fun x => approx (of_real (g x)) n).
  Proof.
    pose proof (approx_real_rep n) as r. strip_truncations. destruct r as [l [ml el]].
    rewrite <- (expectation_ext P _ _ (fun x => ap011 mult (el (f x)) (el (g x)))),
      <- (expectation_ext P _ _ (fun x => el (f x))), <- (expectation_ext P _ _ (fun x => el (g x))).
    exact (expectation_srep_product P f g hfg l l ml ml).
  Qed.

  Theorem lintegral_product_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} `{IsMeasurableMap1 : !IsMeasurableMap g}
      (hfg : IndependentRV P f g) (hf : forall x, 0 ≤ f x) (hg : forall x, 0 ≤ g x)
      `{IsIntegrable0 : !IsIntegrable (pmeasure P) f}
      `{IsIntegrable1 : !IsIntegrable (pmeasure P) g}
    : lintegral (pmeasure P) (fun x => of_real (f x * g x))
      = of_real (expectation P f * expectation P g).
  Proof.
    assert (hu : forall n x, 0 ≤ approx (of_real (f x)) n * approx (of_real (g x)) n).
    { intros n x. exact (Rmult_le_pos _ _ (approx_nonneg _ n) (approx_nonneg _ n)). }
    assert (e : forall x, of_real (f x * g x)
                          = sup_seq (fun n => of_real (approx (of_real (f x)) n
                                                       * approx (of_real (g x)) n))).
    { intros x. refine (sup_seq_of_is_sup _ _ _)^.
      exact (is_sup_of_real_cv _ (fun n => hu n x) (fun n => approx_product_inc _ _ n)
               _ (CV_mult _ _ _ _ (approx_real_cv _ (hf x)) (approx_real_cv _ (hg x)))). }
    rewrite (lintegral_ext (pmeasure P) _ _ e).
    assert (mu' : forall n, IsMeasurableMap (fun x => of_real (approx (of_real (f x)) n
                                                               * approx (of_real (g x)) n))).
    { intros n. pose proof (measurable_approx_real f n). pose proof (measurable_approx_real g n).
      exact _. }
    rewrite (lintegral_sup_seq (pmeasure P) _ mu'
               (fun n x => of_real_le _ _ (approx_product_inc _ _ n))).
    pose proof (integrable_approx_product P f g).
    rewrite (path_forall _ _ (fun n => lintegral_integral (pmeasure P) _ (hu n))).
    rewrite (path_forall _ _ (fun n => ap of_real (expectation_approx_product P f g hfg n))).
    pose proof (integrable_approx_real P f hf). pose proof (integrable_approx_real P g hg).
    apply sup_seq_of_is_sup.
    refine (is_sup_of_real_cv _ _ _ _
              (CV_mult _ _ _ _ (expectation_approx_cv P f hf) (expectation_approx_cv P g hg))).
    - intros n. exact (Rmult_le_pos _ _ (expectation_nonneg P _ (fun x => approx_nonneg _ n))
                         (expectation_nonneg P _ (fun x => approx_nonneg _ n))).
    - intros n.
      pose proof (expectation_mono P _ _ (fun x => approx_succ (of_real (f x)) n)) as p.
      pose proof (expectation_mono P _ _ (fun x => approx_succ (of_real (g x)) n)) as q.
      refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ _ p) (Rmult_le_compat_l _ _ _ _ q)).
      + exact (expectation_nonneg P _ (fun x => approx_nonneg _ n)).
      + exact (expectation_nonneg P _ (fun x => approx_nonneg _ (S n))).
  Qed.

  Theorem integrable_product_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} `{IsMeasurableMap1 : !IsMeasurableMap g}
      (hfg : IndependentRV P f g) (hf : forall x, 0 ≤ f x) (hg : forall x, 0 ≤ g x)
      `{IsIntegrable0 : !IsIntegrable (pmeasure P) f}
      `{IsIntegrable1 : !IsIntegrable (pmeasure P) g}
      : IsIntegrable (pmeasure P) (fun x => f x * g x).
  Proof.
    split; [exact _ |].
    rewrite (lintegral_ext (pmeasure P) _ (fun x => of_real (f x * g x))
               (fun x => ap of_real (Rabs_pos_eq _ (Rmult_le_pos _ _ (hf x) (hg x))))).
    rewrite (lintegral_product_nonneg P f g hfg hf hg). exact (of_real_ne_infty _).
  Qed.

  Theorem expectation_product_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} `{IsMeasurableMap1 : !IsMeasurableMap g}
      (hfg : IndependentRV P f g) (hf : forall x, 0 ≤ f x) (hg : forall x, 0 ≤ g x)
      `{IsIntegrable0 : !IsIntegrable (pmeasure P) f}
      `{IsIntegrable1 : !IsIntegrable (pmeasure P) g}
    : expectation P (fun x => f x * g x) = expectation P f * expectation P g.
  Proof.
    unfold expectation at 1.
    rewrite (integral_nonneg_eq (pmeasure P) _ (fun x => Rmult_le_pos _ _ (hf x) (hg x))),
      (lintegral_product_nonneg P f g hfg hf hg).
    exact (to_real_of_real _ (Rmult_le_pos _ _ (expectation_nonneg P f hf)
                                (expectation_nonneg P g hg))).
  Qed.

End NonNeg.
