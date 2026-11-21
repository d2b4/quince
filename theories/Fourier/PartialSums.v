(** Partial sums of the Fourier series and their means. For an integrable function [f]
    of period [2π], the partial sum is the convolution of [f] with the Dirichlet kernel;
    for a continuous one, the mean of the partial sums is the convolution with the Fejér kernel.
    [Fourier/MeanPolynomial] holds the mean as a trigonometric polynomial.

    Original over [Fourier/KernelProduct], [Fourier/FejerKernel], [Fourier/FejerIntegral]
    and [Fourier/RiemannLebesgue]. The means are those of Proposition 173 in C. Rodriguez's
    MIT 18.102 lecture notes by A. Lin (Spring 2021), p. 83, read on the rendered page.
    The proofs here sum the products of the real system directly.

    Contents:
    1. Partial sums and means as convolutions
    2. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Pi Integral IntegralLinear IntegralContinuous.
From Quince.Measure Require Import MeasurableMap Borel Integrable IntegralLinear L2Inner
  MeasurableReal.
From Quince.Fourier Require Import CircleMeasure CircleReflect RiemannLebesgue FejerKernel FejerIntegral Periodic
  KernelProperties KernelProduct TrigFunctions.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Partial sums and means as convolutions *)

Section Convolution.

  Context `{HasTrChoice 0 nat}.

  Definition fourier_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (N : nat) (x : R) : R
    := trig_sum (fourier_coef f) (S (N + N))%nat x.

  Definition fejer_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (N : nat) (x : R) : R
    := / INR (S N) * sum_range (fun k => fourier_partial f k x) (S N).

  Lemma continuity_pt_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hg : forall y, continuity_pt g y) (x t : R)
    : continuity_pt (fun y => g (x - y)) t.
  Proof.
    apply (continuity_pt_comp (fun y => x - y) g t); [| exact (hg _)].
    exact (continuity_pt_minus _ _ t (continuity_pt_const _ t) (continuity_pt_id t)).
  Qed.

  Lemma circle_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : R -> R) (hu : forall t, continuity_pt u t)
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

  Global Instance integrable_mult_sum_trig `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsIntegrable circle_measure f}
    (M : nat) (x : R)
    : IsIntegrable circle_measure (fun t => f t * sum_range (fun n => trig n t * trig n x) M).
  Proof.
    induction M as [| M IH].
    - assert (e : (fun t => f t * sum_range (fun n => trig n t * trig n x) 0%nat) = (fun _ => 0)).
      { apply path_forall. intros t. cbn. cring_paths. }
      rewrite e. exact (integrable_zero circle_measure).
    - assert (e : (fun t => f t * sum_range (fun n => trig n t * trig n x) (S M))
                  = (fun t => f t * sum_range (fun n => trig n t * trig n x) M
                              + trig M x * (f t * trig M t))).
      { apply path_forall. intros t. rewrite sum_range_succ. cring_paths. }
      pose proof (integrable_mult_trig f M) as im.
      pose proof (integrable_scal circle_measure (trig M x) (fun t => f t * trig M t)) as is.
      rewrite e. exact (integrable_plus circle_measure _ _).
  Qed.

  Lemma circle_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsIntegrable circle_measure f} (M : nat) (x : R)
    : trig_sum (fourier_coef f) M x
      = integral circle_measure
          (fun t => f t * sum_range (fun n => trig n t * trig n x) M).
  Proof.
    unfold trig_sum.
    induction M as [| M IH].
    - assert (e : (fun t => f t * sum_range (fun n => trig n t * trig n x) 0%nat) = (fun _ => 0)).
      { apply path_forall. intros t. cbn. cring_paths. }
      rewrite e, (circle_const 0). cbn. cring_paths.
    - assert (e : (fun t => f t * sum_range (fun n => trig n t * trig n x) (S M))
                  = (fun t => f t * sum_range (fun n => trig n t * trig n x) M
                              + trig M x * (f t * trig M t))).
      { apply path_forall. intros t. rewrite sum_range_succ. cring_paths. }
      pose proof (integrable_mult_trig f M) as im.
      pose proof (integrable_mult_sum_trig f M x) as ism.
      pose proof (integrable_scal circle_measure (trig M x) (fun t => f t * trig M t)) as is.
      rewrite sum_range_succ, IH, e, (integral_plus circle_measure _ _).
      apply ap. rewrite (integral_scal circle_measure (trig M x) (fun t => f t * trig M t)).
      unfold fourier_coef. rewrite l2_inner_at. cring_paths.
  Qed.

  (** [u] is any continuous kernel of period [2π]. *)
  Lemma circle_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsIntegrable circle_measure f} (hp : periodic f)
    (u : R -> R) (hu : forall t, continuity_pt u t) (hup : periodic u) (x : R)
    : integral circle_measure (fun t => f t * u (x - t))
      = integral circle_measure (fun t => u t * f (x - t)).
  Proof.
    pose proof (integrable_circle_reflect f hp x) as i.
    pose proof (integrable_circle_kernel u hu hup _ (IsIntegrable0 := i)) as j.
    refine (_ @ integral_circle_reflect (fun t => u t * f (x - t))
                  (periodic_mult _ _ hup (periodic_reflect f hp x)) x).
    apply ap, path_forall. intros t. cbn beta.
    assert (e : x - (x - t) = t) by cring_paths.
    rewrite e. exact (Rmult_comm _ _).
  Qed.

  Lemma fourier_partial_circle `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsIntegrable circle_measure f} (hp : periodic f)
    (N : nat) (x : R)
    : fourier_partial f N x = integral circle_measure (fun t => dirichlet N t * f (x - t)).
  Proof.
    unfold fourier_partial. rewrite (circle_partial f (IsIntegrable0 := integrable_circle_lift f hp)).
    refine (_ @ circle_kernel f hp (dirichlet N) (continuity_pt_dirichlet N)
                  (dirichlet_periodic N) x).
    apply ap, path_forall. intros t. rewrite trig_kernel_sum. reflexivity.
  Qed.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (hf : forall x, continuity_pt f x) (hp : periodic f).

  Lemma fejer_mean_circle (N : nat) (x : R)
    : fejer_mean f N x = integral circle_measure (fun t => fejer_kernel N t * f (x - t)).
  Proof.
    pose proof (integrable_circle_continuous f hf).
    assert (c : forall k t, continuity_pt (fun y => dirichlet k y * f (x - y)) t).
    { intros k t. exact (continuity_pt_mult _ _ t (continuity_pt_dirichlet k t)
                           (continuity_pt_reflect f hf x t)). }
    unfold fejer_mean.
    rewrite (sum_range_ext _ _ _ (fun k _ => fourier_partial_circle f hp k x)).
    rewrite <- (circle_sum_range (fun k y => dirichlet k y * f (x - y)) c).
    assert (m : IsMeasurableMap (fun t => sum_range (fun k => dirichlet k t * f (x - t)) (S N))).
    { exact (measurable_of_continuity_pt _
               (fun t => continuity_pt_sum_range (fun k y => dirichlet k y * f (x - y)) _ t
                           (fun k => c k t))). }
    refine ((integral_scal circle_measure _ _)^ @ _).
    apply ap, path_forall. intros t. unfold fejer_kernel.
    rewrite <- (sum_range_mult_r (f (x - t))). cring_paths.
  Qed.

  Theorem fourier_partial_dirichlet (N : nat) (x : R)
    (pr : Riemann_integrable (fun t => dirichlet N t * f (x - t)) (- pi) pi)
    : fourier_partial f N x = RiemannInt _ (- pi) pi pr.
  Proof.
    pose proof (integrable_circle_continuous f hf).
    refine (fourier_partial_circle f hp N x @ integral_circle_continuous _ _ pr).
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

  Context (f : R -> R) (x : R).

  Example fourier_partial_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
    : fourier_partial f 0%nat x = 0 + fourier_coef f 0%nat * trig 0%nat x := idpath.

  Example fejer_mean_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
    : fejer_mean f 0%nat x = / INR 1%nat * (0 + fourier_partial f 0%nat x) := idpath.

End Examples.
