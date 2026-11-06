(** Theorem 3 of Soudry et al., its direction, for every linearly
    separable dataset: the gradient-descent iterates satisfy
    [w(t)/‖w(t)‖ → ŵ/‖ŵ‖], with [ŵ] the max-margin vector of the whole
    dataset ([theorem3_direction]).

    The input is DeepLearning/StageLogLog's [theorem3_loglog_stop],
    [‖w(t) - ŵ ln t‖ ≤ A ln ln t + C] for [t > T], and
    DeepLearning/ImplicitBias's [direction_of_loglog_residual] turns it
    into the limit. The first stage's [ŵ₀] is the max-margin vector of
    the data itself, so it is not [0] once there is a point
    ([MaxMargin.max_margin_pos]).

    The paper states the limit for step [η < 2β⁻¹σ_max⁻²(X)] and a
    [β]-smooth loss with an exponential tail; here, as in StageLogLog,
    the step is [1/L] for a nonnegative [L]-smooth risk and the tail is
    DeepLearning/StageResInner's hypotheses on [ℓ'].

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Theorem 3 (p. 4): the limit of
    [w(t)/‖w(t)‖], there read off eq. 3.

    Contents:
    1. Theorem 3's direction

    Layer: DeepLearning.
    Dependencies: DeepLearning StageLogLog, ImplicitBias,
    MaxMarginStages, MaxMargin, LossRisk, LogisticSeparable;
    Optimization Smooth, GradientDescent; Analysis Sqrt, Exp;
    Topology InnerNorm; LinearAlgebra DotProduct, EuclideanNorm,
    InnerProduct; Algebra Module, FreeModule; Reals Axioms, Derived,
    Ring, Order; Hierarchy FinSets, Operations, Notations, Orders,
    Projective; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import Sqrt Exp.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import LogisticSeparable LossRisk MaxMargin MaxMarginStages
  ImplicitBias StageLogLog.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. Theorem 3's direction *)

Section Theorem3Direction.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin (S N) -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (M mup mum delta : R) (hmup : 0 < mup) (hmum : 0 < mum) (hM0 : 0 ≤ M) (hdelta0 : 0 < delta)
    (dl : R -> R) (up um : R) (hneg : forall u, dl u < 0)
    (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
    (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
    (hupM : up ≤ M) (humM : um ≤ M) (hMm : exp (- (mum * M)) ≤ / 2)
    (hdelta : forall u, u ≤ M -> delta ≤ - dl u)
    (L : R) (w0 : fvec (R := R) d) (hL : / L = eta) (hL0 : 0 < L)
    (f : fvec (R := R) d -> R) (hf : IsSmoothVec L f (loss_grad X dl)) (f0 : forall v, 0 ≤ f v).

  Local Notation nrm := (inner_norm (dot (n := d))).
  Local Notation wh := (st_wh X (mm_stage X sep 0)).
  Local Notation w := (gd_iter L (loss_grad X dl) w0).

  (** The first stage's max-margin vector is not [0]. *)
  Lemma wh0_pos : 0 < nrm wh.
  Proof.
    rewrite inner_norm_at.
    exact (sqrt_lt_pos _ (max_margin_pos (N := S N) _ (inr tt) _
                            (st_wh_max_margin X (mm_stage X sep 0)))).
  Qed.

  (** Theorem 3's direction for every nonempty separable dataset:
      [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem theorem3_direction (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        nrm (scalar (/ nrm (w t)) (w t) - scalar (/ nrm wh) wh) < eps}.
  Proof.
    destruct (theorem3_loglog_stop X sep eta heta M mup mum delta hmup hmum hM0 hdelta0 dl up um
                hneg htp htm hupM humM hMm hdelta L w0 hL hL0 f hf f0) as [A [C [T hT]]].
    exact (direction_of_loglog_residual w wh wh0_pos A C T hT eps he).
  Qed.

End Theorem3Direction.
