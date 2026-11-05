(** The Lebesgue integral of a continuous function on an interval agrees
    with section 5's integral. A continuous function on [R] is Borel
    measurable and bounded on bounded intervals (ExtremeValue), so
    LebesgueRiemann applies: [RiemannInt f a b] is the Lebesgue integral
    of [f] on [[a, b)].

    A function [g] continuous only on [[a, b]] agrees there with
    [g ∘ clamp a b] ([clamped]), continuous everywhere, so [g] cut to
    [[a, b)] or to [[a, b]] is measurable and integrable, with
    [RiemannInt g a b] as its Lebesgue integral ([lebesgue_riemann_on],
    [lebesgue_riemann_closed_on]). The densities of Probability that
    are unbounded at an end of their interval are integrated over such
    cuts.

    Original; Folland, *Real Analysis*, section 2.4 (Theorem 2.28 a), for
    the statement.

    Contents:
    1. Continuous functions
    2. Functions continuous on a closed interval

    Layer: Measure.
    Dependencies: LebesgueRiemann, LebesgueIntervals, IndicatorReal,
    Integrable, LebesgueBorel, MeasurableReal, ExtendedSeries, Borel,
    SigmaAlgebra, MeasurableMap; Analysis Continuity, ExtremeValue,
    Integral, IntegralContinuous, ImproperShift; Topology RealMetric,
    CompactInterval; Numbers Linarith; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs, MinMax; Hierarchy Operations, Notations,
    Orders, Projective; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity ExtremeValue Integral IntegralContinuous
  ImproperShift.
From Quince.Topology Require Import RealMetric CompactInterval.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedSeries LebesgueBorel
  MeasurableReal Integrable IndicatorReal LebesgueIntervals LebesgueRiemann.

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

(** * 2. Functions continuous on a closed interval *)

Section ContinuousOn.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
    (g : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on g a b).

  (** [g] read through [clamp a b]. *)
  Definition clamped (x : R) : R := g (clamp a b x).

  Example clamped_at (x : R) : clamped x = g (Rmax a (Rmin b x)) := idpath.

  Lemma continuity_clamped (x : R) : continuity_pt clamped x.
  Proof.
    refine (continuity_pt_comp (clamp a b) g x (continuity_pt_clamp _ _ x) _).
    exact (hc _ (clamp_lo _ _ _) (clamp_hi _ _ _ hab)).
  Qed.

  Lemma clamped_on (y : R) (p : a ≤ y) (q : y ≤ b) : g y = clamped y.
  Proof. unfold clamped. rewrite (clamp_id _ _ y p q). reflexivity. Qed.

  (** Cut to a part of [[a, b]], [g] and [clamped] agree. *)
  Lemma rind_clamped (A : R -> HProp) (hA : forall x, A x -> (a ≤ x) * (x ≤ b))
    : (fun x => rind A x * g x) = (fun x => rind A x * clamped x).
  Proof.
    apply path_forall. intro x. destruct (LEM (A x) _) as [p | no].
    - destruct (hA x p) as [l u]. rewrite (clamped_on x l u). reflexivity.
    - rewrite !(rind_out _ x no). ring_paths.
  Qed.

  Lemma piece_clamped : piece g a b = piece clamped a b.
  Proof. exact (rind_clamped (ico a b) (fun x p => (fst p, Rlt_le_incl _ _ (snd p)))). Qed.

  Lemma closed_clamped
    : (fun x => rind (closed_interval a b) x * g x)
      = (fun x => rind (closed_interval a b) x * clamped x).
  Proof. exact (rind_clamped (closed_interval a b) (fun x p => p)). Qed.

  #[local] Instance measurable_clamped : IsMeasurableMap clamped
    := measurable_f _ continuity_clamped.

  Lemma measurable_piece_on : IsMeasurableMap (piece g a b).
  Proof.
    rewrite piece_clamped. unfold piece.
    pose proof (measurable_rind (ico a b) (measurable_ico _ _)). exact _.
  Qed.

  Lemma measurable_closed_on : IsMeasurableMap (fun x => rind (closed_interval a b) x * g x).
  Proof.
    rewrite closed_clamped.
    pose proof (measurable_rind (closed_interval a b) (borel_closed_interval _ _)). exact _.
  Qed.

  Lemma integrable_piece_on : IsIntegrable lebesgue (piece g a b).
  Proof.
    rewrite piece_clamped.
    exact (integrable_piece _ (locally_bounded_continuous _ continuity_clamped) a b).
  Qed.

  Lemma integrable_closed_on
    : IsIntegrable lebesgue (fun x => rind (closed_interval a b) x * g x).
  Proof.
    rewrite closed_clamped.
    pose proof (locally_bounded_continuous _ continuity_clamped a b hab) as bd.
    strip_truncations. destruct bd as [B hB].
    refine (integrable_rind_mult lebesgue _ (borel_closed_interval _ _) _ clamped B
              (fun x r => hB x (fst r) (snd r))).
    rewrite (lebesgue_closed_interval _ _ hab). exact (of_real_ne_infty _).
  Qed.

  Theorem lebesgue_riemann_on (pr : Riemann_integrable g a b)
    : RiemannInt g a b pr = integral lebesgue (piece g a b).
  Proof.
    rewrite piece_clamped, <- (lebesgue_riemann_continuous clamped continuity_clamped a b hab).
    apply RiemannInt_ext_on. exact clamped_on.
  Qed.

  Corollary lebesgue_riemann_closed_on (pr : Riemann_integrable g a b)
    : RiemannInt g a b pr = integral lebesgue (fun x => rind (closed_interval a b) x * g x).
  Proof.
    rewrite closed_clamped,
      (lebesgue_riemann_closed clamped (locally_bounded_continuous _ continuity_clamped) a b hab),
      <- piece_clamped.
    exact (lebesgue_riemann_on pr).
  Qed.

End ContinuousOn.
