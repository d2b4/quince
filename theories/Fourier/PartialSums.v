(** Partial sums of the Fourier series and their means. For a continuous function [f]
    of period [2π], the partial sum is the convolution of [f] with the Dirichlet kernel
    and the mean of the partial sums the convolution with the Fejér kernel.
    [Fourier/MeanPolynomial] holds the mean as a trigonometric polynomial.

    Original over [Fourier/KernelProduct], [Fourier/FejerKernel], [Fourier/FejerIntegral]
    and [Fourier/RiemannLebesgue]. The means are those of Proposition 173 in C. Rodriguez's
    MIT 18.102 lecture notes by A. Lin (Spring 2021), p. 83, read on the rendered page.
    The proofs here sum the products of the real system directly.

    Contents:
    1. Partial sums and means as convolutions
    2. Examples

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum Projective.
From Quince.Reals Require Import Axioms Ring.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Pi Integral IntegralLinear IntegralContinuous.
From Quince.Measure Require Import MeasurableMap Borel Integrable IntegralLinear L2Inner
  MeasurableReal.
From Quince.Fourier Require Import CircleMeasure RiemannLebesgue FejerKernel FejerIntegral Periodic
  KernelProperties KernelProduct TrigFunctions.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Partial sums and means as convolutions *)

Section Convolution.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Definition fourier_partial (f : R -> R) (N : nat) (x : R) : R
    := sum_range (fun n => fourier_coef f n * trig n x) (S (N + N))%nat.

  Definition fejer_mean (f : R -> R) (N : nat) (x : R) : R
    := / INR (S N) * sum_range (fun k => fourier_partial f k x) (S N).

  Lemma continuity_pt_reflect (g : R -> R) (hg : forall y, continuity_pt g y) (x t : R)
    : continuity_pt (fun y => g (x - y)) t.
  Proof.
    apply (continuity_pt_comp (fun y => x - y) g t); [| exact (hg _)].
    exact (continuity_pt_minus _ _ t (continuity_pt_const _ t) (continuity_pt_id t)).
  Qed.

  Lemma circle_le (u v : R -> R) (hu : forall t, continuity_pt u t)
    (hv : forall t, continuity_pt v t)
    (h : forall t, - pi ≤ t -> t ≤ pi -> u t ≤ v t)
    : integral circle_measure u ≤ integral circle_measure v.
  Proof.
    pose proof pi_pos.
    assert (l : - pi ≤ pi) by linarith.
    pose (pu := continuity_implies_RiemannInt u _ _ l (fun t _ _ => hu t)).
    pose (pv := continuity_implies_RiemannInt v _ _ l (fun t _ _ => hv t)).
    rewrite (integral_circle_continuous u hu pu), (integral_circle_continuous v hv pv).
    exact (RiemannInt_le u v _ _ pu pv h).
  Qed.

  Lemma circle_reflect (g : R -> R) (hg : forall t, continuity_pt g t) (hp : periodic g) (x : R)
    : integral circle_measure (fun t => g (x - t)) = integral circle_measure g.
  Proof.
    pose proof pi_pos.
    assert (l : - pi ≤ pi) by linarith.
    pose (pg := continuity_implies_RiemannInt g _ _ l (fun t _ _ => hg t)).
    pose (pr := continuity_implies_RiemannInt _ _ _ l
                  (fun t _ _ => continuity_pt_reflect g hg x t)).
    rewrite (integral_circle_continuous _ (continuity_pt_reflect g hg x) pr),
      (integral_circle_continuous g hg pg).
    exact (periodic_RiemannInt_reflect g hg hp x pg pr).
  Qed.

  Context (f : R -> R) (hf : forall x, continuity_pt f x) (hp : periodic f).

  Lemma circle_partial (M : nat) (x : R)
    : sum_range (fun n => fourier_coef f n * trig n x) M
      = integral circle_measure
          (fun t => f t * sum_range (fun n => trig n t * trig n x) M).
  Proof.
    assert (c : forall n t, continuity_pt (fun y => trig n y * trig n x) t).
    { intros n t. apply continuity_pt_mult; [exact (continuity_pt_trig n t) |].
      apply continuity_pt_const. }
    induction M as [| M IH].
    - assert (e : (fun t => f t * sum_range (fun n => trig n t * trig n x) 0%nat) = (fun _ => 0)).
      { apply path_forall. intros t. cbn. ring_paths. }
      rewrite e, (circle_const 0). cbn. ring_paths.
    - rewrite sum_range_succ, IH.
      assert (cs : forall t, continuity_pt (fun y => f y * sum_range (fun n => trig n y * trig n x) M) t).
      { intros t. apply continuity_pt_mult; [exact (hf t) |].
        apply (continuity_pt_sum_range (fun n y => trig n y * trig n x)). intros k. exact (c k t). }
      assert (cl : forall t, continuity_pt (fun y => f y * (trig M y * trig M x)) t).
      { intros t. exact (continuity_pt_mult _ _ t (hf t) (c M t)). }
      pose proof (integrable_circle_continuous _ cs).
      pose proof (integrable_circle_continuous _ cl).
      assert (e : (fun t => f t * sum_range (fun n => trig n t * trig n x) (S M))
                  = (fun t => f t * sum_range (fun n => trig n t * trig n x) M
                              + f t * (trig M t * trig M x))).
      { apply path_forall. intros t. rewrite sum_range_succ. ring_paths. }
      rewrite e, (integral_plus circle_measure _ _).
      apply ap.
      assert (cm : forall t, continuity_pt (fun y => f y * trig M y) t).
      { intros t. exact (continuity_pt_mult _ _ t (hf t) (continuity_pt_trig M t)). }
      pose proof (measurable_of_continuity_pt _ cm).
      unfold fourier_coef. rewrite l2_inner_at.
      refine (_ @ (integral_scal circle_measure (trig M x) (fun y => f y * trig M y))^ @ _).
      + ring_paths.
      + apply ap, path_forall. intros t. ring_paths.
  Qed.

  (** [u] is any continuous kernel of period [2π]. *)
  Lemma circle_kernel (u : R -> R) (hu : forall t, continuity_pt u t) (hup : periodic u) (x : R)
    : integral circle_measure (fun t => f t * u (x - t))
      = integral circle_measure (fun t => u t * f (x - t)).
  Proof.
    refine (_ @ circle_reflect (fun t => u t * f (x - t))
                  (fun t => continuity_pt_mult _ _ t (hu t) (continuity_pt_reflect f hf x t))
                  (periodic_mult _ _ hup (periodic_reflect f hp x)) x).
    apply ap, path_forall. intros t. cbn beta.
    assert (e : x - (x - t) = t) by ring_paths.
    rewrite e. exact (Rmult_comm _ _).
  Qed.

  Lemma fourier_partial_circle (N : nat) (x : R)
    : fourier_partial f N x = integral circle_measure (fun t => dirichlet N t * f (x - t)).
  Proof.
    unfold fourier_partial. rewrite circle_partial.
    refine (_ @ circle_kernel (dirichlet N) (continuity_pt_dirichlet N) (dirichlet_periodic N) x).
    apply ap, path_forall. intros t. rewrite trig_kernel_sum. reflexivity.
  Qed.

  Lemma fejer_mean_circle (N : nat) (x : R)
    : fejer_mean f N x = integral circle_measure (fun t => fejer_kernel N t * f (x - t)).
  Proof.
    assert (c : forall k t, continuity_pt (fun y => dirichlet k y * f (x - y)) t).
    { intros k t. exact (continuity_pt_mult _ _ t (continuity_pt_dirichlet k t)
                           (continuity_pt_reflect f hf x t)). }
    unfold fejer_mean.
    rewrite (sum_range_ext _ _ _ (fun k _ => fourier_partial_circle k x)).
    rewrite <- (circle_sum_range (fun k y => dirichlet k y * f (x - y)) c).
    assert (m : IsMeasurableMap (fun t => sum_range (fun k => dirichlet k t * f (x - t)) (S N))).
    { exact (measurable_of_continuity_pt _
               (fun t => continuity_pt_sum_range (fun k y => dirichlet k y * f (x - y)) _ t
                           (fun k => c k t))). }
    refine ((integral_scal circle_measure _ _)^ @ _).
    apply ap, path_forall. intros t. unfold fejer_kernel.
    rewrite <- (sum_range_mult_r (f (x - t))). ring_paths.
  Qed.

  Theorem fourier_partial_dirichlet (N : nat) (x : R)
    (pr : Riemann_integrable (fun t => dirichlet N t * f (x - t)) (- pi) pi)
    : fourier_partial f N x = RiemannInt _ (- pi) pi pr.
  Proof.
    refine (fourier_partial_circle N x @ integral_circle_continuous _ _ pr).
    intros t. exact (continuity_pt_mult _ _ t (continuity_pt_dirichlet N t)
                       (continuity_pt_reflect f hf x t)).
  Qed.

  Theorem fejer_mean_kernel (N : nat) (x : R)
    (pr : Riemann_integrable (fun t => fejer_kernel N t * f (x - t)) (- pi) pi)
    : fejer_mean f N x = RiemannInt _ (- pi) pi pr.
  Proof.
    refine (fejer_mean_circle N x @ integral_circle_continuous _ _ pr).
    intros t. exact (continuity_pt_mult _ _ t (continuity_pt_fejer N t)
                       (continuity_pt_reflect f hf x t)).
  Qed.

End Convolution.

(** * 2. Examples *)

Section Examples.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (f : R -> R) (x : R).

  Example fourier_partial_zero_at
    : fourier_partial f 0%nat x = 0 + fourier_coef f 0%nat * trig 0%nat x := idpath.

  Example fejer_mean_zero_at
    : fejer_mean f 0%nat x = / INR 1%nat * (0 + fourier_partial f 0%nat x) := idpath.

End Examples.
