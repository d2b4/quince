(** The Lebesgue integral of a continuous function on an interval agrees
    with section 5's integral. A continuous function on [R] is Borel
    measurable and bounded on bounded intervals (ExtremeValue), so
    LebesgueRiemann applies: [RiemannInt f a b] is the Lebesgue integral
    of [f] on [[a, b)].

    Original; Folland, *Real Analysis*, section 2.4 (Theorem 2.28 a), for
    the statement.

    Contents:
    1. Continuous functions

    Layer: Measure.
    Dependencies: LebesgueRiemann, LebesgueIntervals, IndicatorReal,
    Integrable, LebesgueBorel, MeasurableReal, Borel, SigmaAlgebra,
    MeasurableMap; Analysis Continuity, ExtremeValue, Integral,
    IntegralContinuous; Topology RealMetric, CompactInterval; Numbers
    Linarith; Reals Axioms, Order, Inequalities, Abs, MinMax; Hierarchy
    Operations, Notations, Orders, OrderedRing; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity ExtremeValue Integral IntegralContinuous.
From Quince.Topology Require Import RealMetric CompactInterval.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel LebesgueBorel MeasurableReal
  Integrable IndicatorReal LebesgueIntervals LebesgueRiemann.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Continuous functions *)

Section Continuous.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
    (f : R -> R) (hf : forall x, continuity_pt f x).

  #[local] Instance measurable_f : IsMeasurableMap f
    := @borel_continuous_R _ f (iscontinuous_of_pt f hf).

  Lemma locally_bounded_continuous : locally_bounded f.
  Proof.
    intros a c l.
    pose proof (continuity_ab_bound f a c l (fun x _ _ => hf x)) as b1.
    pose proof (continuity_ab_bound (fun y => - f y) a c l
                  (fun x _ _ => continuity_pt_opp f x (hf x))) as b2.
    strip_truncations. destruct b1 as [B1 b1], b2 as [B2 b2].
    refine (tr (Rmax B1 B2; _)). intros x lx ux. apply Rabs_le.
    - pose proof (b2 x lx ux). pose proof (Rmax_r B1 B2). linarith.
    - pose proof (b1 x lx ux). pose proof (Rmax_l B1 B2). linarith.
  Qed.

  Corollary lebesgue_riemann_continuous (a b : R) (hab : a ≤ b)
    : RiemannInt f a b (continuity_implies_RiemannInt f a b hab (fun x _ _ => hf x))
      = integral lebesgue (piece f a b).
  Proof. exact (lebesgue_riemann f locally_bounded_continuous a b _). Qed.

End Continuous.
