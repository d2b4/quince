(** The expectation of a product of independent random variables. For
    independent integrable [f] and [g], splitting both into positive and
    negative parts writes [f g] as a combination of four products of
    independent non-negative integrable random variables
    (IndependentNonneg), so [f g] is integrable with
    [E (f g) = E f E g].

    Original; Durrett, *Probability: Theory and Examples*, section 2.1
    (Theorem 2.1.12), for the statement.

    Contents:
    1. Positive and negative parts
    2. Products of integrable random variables

    Layer: Probability.
    Dependencies: IndependentNonneg, IndependentSimple, MarkovIntegral,
    LebesgueExpectation, Independence, RandomVariable,
    ProbabilityMeasure; Measure ExtendedToReal,
    DominatedConvergence, IndicatorReal, IntegralLinear, Integrable,
    IntegralScaling, IntegralAdditive, Integral, SimpleStandard,
    SimpleIntegral, SimpleFunction, SimpleApproximation, MeasurableExtended,
    MeasurableReal, ExtendedLimits, LebesgueHalfLine, Measure,
    ExtendedSeries, ExtendedSup, ExtendedReal, Borel, MeasurableMap,
    SigmaAlgebra;
    Analysis Sequences, LimitAlgebra; Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Abs, MinMax, Parts; Hierarchy Operations, Notations, Orders,
    OrderedRing, HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs MinMax Parts.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries Measure LebesgueHalfLine MeasurableReal MeasurableExtended SimpleFunction
  SimpleApproximation
  SimpleIntegral SimpleStandard Integral IntegralAdditive IntegralScaling Integrable
  IntegralLinear IndicatorReal DominatedConvergence ExtendedLimits ExtendedToReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  LebesgueExpectation MarkovIntegral IndependentSimple IndependentNonneg.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Positive and negative parts *)

Section General.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  Lemma Rabs_Rmax_pos_le (t : R) : Rabs (Rmax t 0) ≤ Rabs t.
  Proof. rewrite (Rabs_pos_eq _ (Rmax_r t 0)). exact (Rmax_lub _ _ _ (Rle_abs t) (Rabs_pos t)). Qed.

  Lemma Rabs_Rmax_neg_le (t : R) : Rabs (Rmax (- t) 0) ≤ Rabs t.
  Proof.
    rewrite (Rabs_pos_eq _ (Rmax_r _ 0)). refine (Rmax_lub _ _ _ _ (Rabs_pos t)).
    rewrite <- (Rabs_Ropp t). exact (Rle_abs _).
  Qed.

  Lemma integrable_part_pos (h : X -> R) `{!IsIntegrable (pmeasure P) h}
    : IsIntegrable (pmeasure P) (fun x => Rmax (h x) 0).
  Proof. exact (integrable_dominated (pmeasure P) _ h (fun x => Rabs_Rmax_pos_le (h x))). Qed.

  Lemma integrable_part_neg (h : X -> R) `{!IsIntegrable (pmeasure P) h}
    : IsIntegrable (pmeasure P) (fun x => Rmax (- h x) 0).
  Proof. exact (integrable_dominated (pmeasure P) _ h (fun x => Rabs_Rmax_neg_le (h x))). Qed.

  Lemma expectation_parts (h : X -> R) `{!IsIntegrable (pmeasure P) h}
    : expectation P h = expectation P (fun x => Rmax (h x) 0)
                        - expectation P (fun x => Rmax (- h x) 0).
  Proof.
    pose proof (integrable_part_pos h). pose proof (integrable_part_neg h).
    rewrite (expectation_ext P h (fun x => Rmax (h x) 0 + - Rmax (- h x) 0)
               (fun x => (pos_part_minus_neg_part (h x))^)).
    rewrite (expectation_plus P (fun x => Rmax (h x) 0) (fun x => - Rmax (- h x) 0)),
      (expectation_opp P (fun x => Rmax (- h x) 0)).
    reflexivity.
  Qed.

  Lemma product_parts (y z : R)
    : y * z = (Rmax y 0 * Rmax z 0 + - (Rmax y 0 * Rmax (- z) 0))
              + (- (Rmax (- y) 0 * Rmax z 0) + Rmax (- y) 0 * Rmax (- z) 0).
  Proof.
    transitivity ((Rmax y 0 - Rmax (- y) 0) * (Rmax z 0 - Rmax (- z) 0)).
    - rewrite !pos_part_minus_neg_part. reflexivity.
    - ring_paths.
  Qed.

  (** * 2. Products of integrable random variables *)

  Context (f g : X -> R) `{!IsIntegrable (pmeasure P) f} `{!IsIntegrable (pmeasure P) g}
    (hfg : IndependentRV P f g).

  Theorem independent_product
    : IsIntegrable (pmeasure P) (fun x => f x * g x)
      * (expectation P (fun x => f x * g x) = expectation P f * expectation P g).
  Proof.
    pose proof (integrable_part_pos f). pose proof (integrable_part_neg f).
    pose proof (integrable_part_pos g). pose proof (integrable_part_neg g).
    assert (mi : IsMeasurableMap (fun y : R => y)) by exact measurable_idmap.
    assert (mo : IsMeasurableMap (fun y : R => - y)) by exact (measurable_real_opp (fun y : R => y)).
    assert (mn : IsMeasurableMap (fun y : R => Rmax (- y) 0))
      by exact (measurable_real_max (fun y : R => - y) (fun _ => 0)).
    pose (fp := fun x => Rmax (f x) 0). pose (fn := fun x => Rmax (- f x) 0).
    pose (gp := fun x => Rmax (g x) 0). pose (gn := fun x => Rmax (- g x) 0).
    assert (ipp : IsIntegrable (pmeasure P) (fun x => fp x * gp x))
      by exact (integrable_product_nonneg P fp gp
                  (independent_compose P f g hfg (fun y => Rmax y 0) (fun y => Rmax y 0))
                  (fun x => Rmax_r _ _) (fun x => Rmax_r _ _)).
    assert (ipn : IsIntegrable (pmeasure P) (fun x => fp x * gn x))
      by exact (integrable_product_nonneg P fp gn
                  (independent_compose P f g hfg (fun y => Rmax y 0) (fun y => Rmax (- y) 0))
                  (fun x => Rmax_r _ _) (fun x => Rmax_r _ _)).
    assert (inp : IsIntegrable (pmeasure P) (fun x => fn x * gp x))
      by exact (integrable_product_nonneg P fn gp
                  (independent_compose P f g hfg (fun y => Rmax (- y) 0) (fun y => Rmax y 0))
                  (fun x => Rmax_r _ _) (fun x => Rmax_r _ _)).
    assert (inn : IsIntegrable (pmeasure P) (fun x => fn x * gn x))
      by exact (integrable_product_nonneg P fn gn
                  (independent_compose P f g hfg (fun y => Rmax (- y) 0) (fun y => Rmax (- y) 0))
                  (fun x => Rmax_r _ _) (fun x => Rmax_r _ _)).
    pose proof (expectation_product_nonneg P fp gp
                  (independent_compose P f g hfg (fun y => Rmax y 0) (fun y => Rmax y 0))
                  (fun x => Rmax_r _ _) (fun x => Rmax_r _ _)) as epp.
    pose proof (expectation_product_nonneg P fp gn
                  (independent_compose P f g hfg (fun y => Rmax y 0) (fun y => Rmax (- y) 0))
                  (fun x => Rmax_r _ _) (fun x => Rmax_r _ _)) as epn.
    pose proof (expectation_product_nonneg P fn gp
                  (independent_compose P f g hfg (fun y => Rmax (- y) 0) (fun y => Rmax y 0))
                  (fun x => Rmax_r _ _) (fun x => Rmax_r _ _)) as enp.
    pose proof (expectation_product_nonneg P fn gn
                  (independent_compose P f g hfg (fun y => Rmax (- y) 0) (fun y => Rmax (- y) 0))
                  (fun x => Rmax_r _ _) (fun x => Rmax_r _ _)) as enn.
    pose proof (integrable_opp (pmeasure P) (fun x => fp x * gn x)).
    pose proof (integrable_opp (pmeasure P) (fun x => fn x * gp x)).
    pose proof (integrable_plus (pmeasure P) (fun x => fp x * gp x) (fun x => - (fp x * gn x))).
    pose proof (integrable_plus (pmeasure P) (fun x => - (fn x * gp x)) (fun x => fn x * gn x)).
    rewrite (path_forall (fun x => f x * g x)
               (fun x => (fp x * gp x + - (fp x * gn x)) + (- (fn x * gp x) + fn x * gn x))
               (fun x => product_parts (f x) (g x))).
    split.
    - exact (integrable_plus (pmeasure P) (fun x => fp x * gp x + - (fp x * gn x))
               (fun x => - (fn x * gp x) + fn x * gn x)).
    - rewrite (expectation_plus P (fun x => fp x * gp x + - (fp x * gn x))
                 (fun x => - (fn x * gp x) + fn x * gn x)),
        (expectation_plus P (fun x => fp x * gp x) (fun x => - (fp x * gn x))),
        (expectation_plus P (fun x => - (fn x * gp x)) (fun x => fn x * gn x)),
        (expectation_opp P (fun x => fp x * gn x)), (expectation_opp P (fun x => fn x * gp x)),
        epp, epn, enp, enn, (expectation_parts f), (expectation_parts g).
      unfold fp, fn, gp, gn. ring_paths.
  Qed.

End General.
