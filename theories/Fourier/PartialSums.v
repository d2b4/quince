(** Partial sums of the Fourier series and their means. For a continuous function [f]
    of period [2π], the partial sum is the convolution of [f] with the Dirichlet kernel
    and the mean of the partial sums the convolution with the Fejér kernel. The mean of
    any function is a combination of the first [2 N + 1] functions of the trigonometric
    system.

    Original over [Fourier/FejerKernel], [Fourier/FejerIntegral] and
    [Fourier/RiemannLebesgue]. The means are those of Proposition 173 in C. Rodriguez's
    MIT 18.102 lecture notes by A. Lin (Spring 2021), p. 83, read on the rendered page.
    The proofs here sum the products of the real system directly.

    Contents:
    1. The system's product sums to the Dirichlet kernel
    2. Partial sums and means as convolutions
    3. The mean is a trigonometric polynomial
    4. Examples

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigIdentities Pi Sqrt Integral
  IntegralLinear IntegralContinuous.
From Quince.Measure Require Import MeasurableMap Borel Integrable IntegralLinear L2Inner.
From Quince.Fourier Require Import CircleMeasure TrigSystem RiemannLebesgue FejerKernel
  FejerIntegral Periodic.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The system's product sums to the Dirichlet kernel *)

Lemma trig_half_double (N : nat) : trig_half (N + N)%nat = (N, false).
Proof.
  induction N as [| N IH]; [reflexivity |].
  change (S N + S N)%nat with (S (N + S N))%nat. rewrite nat_add_succ_r.
  cbn [trig_half]. rewrite IH. reflexivity.
Qed.

Section Kernel.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma trig_even (N : nat) (x : R)
    : trig (N + N)%nat x = trig_norm N * cos (INR N * x).
  Proof. unfold trig. rewrite trig_half_double. reflexivity. Qed.

  Lemma trig_odd (N : nat) (x : R)
    : trig (S (N + N))%nat x = / sqrt pi * sin (INR (S N) * x).
  Proof. unfold trig. cbn [trig_half]. rewrite trig_half_double. reflexivity. Qed.

  Lemma inv_sqrt_mul (y : R) (hy : 0 < y) : / sqrt y * / sqrt y = / y.
  Proof.
    pose proof (sqrt_lt_pos y hy) as s.
    refine (_ @ ap (fun u => / u) (sqrt_sqrt y (Rlt_le_incl _ _ hy))). field_lra.
  Qed.

  Lemma cos_freq_difference (a x t : R)
    : cos (a * (x - t)) = cos (a * t) * cos (a * x) + sin (a * t) * sin (a * x).
  Proof.
    assert (e : a * (x - t) = a * x + - (a * t)) by ring_paths.
    rewrite e, (snd (sin_cos_plus _ _)), (fst (sin_cos_neg _)), (snd (sin_cos_neg _)).
    ring_paths.
  Qed.

  Lemma trig_even_succ (N : nat) (x : R)
    : trig (S (S (N + N)))%nat x = / sqrt pi * cos (INR (S N) * x).
  Proof. unfold trig. cbn [trig_half]. rewrite trig_half_double. reflexivity. Qed.

  Lemma trig_kernel_sum (N : nat) (t x : R)
    : sum_range (fun n => trig n t * trig n x) (S (N + N))%nat = dirichlet N (x - t).
  Proof.
    pose proof pi_pos as hpi. pose proof Rlt_0_2.
    induction N as [| N IH].
    - change (0 + trig 0 t * trig 0 x = / (2 * pi) * (1 + 2 * 0)).
      change (0 + / sqrt (2 * pi) * cos (INR 0 * t) * (/ sqrt (2 * pi) * cos (INR 0 * x))
              = / (2 * pi) * (1 + 2 * 0)).
      assert (e : forall y, cos (INR 0 * y) = 1).
      { intros y. refine (ap cos _ @ cos_0). cbn. ring_paths. }
      rewrite e, e.
      pose proof (inv_sqrt_mul (2 * pi) two_pi_pos) as q.
      refine (_ @ ap (fun u => u * 1) q @ _); ring_paths.
    - change (S N + S N)%nat with (S (N + S N))%nat. rewrite nat_add_succ_r.
      rewrite sum_range_succ_r, sum_range_succ_r, IH, trig_odd, trig_odd, trig_even_succ, trig_even_succ.
      unfold dirichlet at 1 2. rewrite sum_range_succ_r, cos_freq_difference.
      pose proof (inv_sqrt_mul pi hpi) as q.
      generalize (sum_range (fun k => cos (INR (S k) * (x - t))) N),
        (sin (INR (S N) * t)), (sin (INR (S N) * x)),
        (cos (INR (S N) * t)), (cos (INR (S N) * x)). intros u st sx ct cx.
      refine ((_ : _ = / (2 * pi) * (1 + 2 * u) + (/ sqrt pi * / sqrt pi) * (st * sx + ct * cx)) @ _).
      + ring_paths.
      + rewrite q. field_lra.
  Qed.

End Kernel.

(** * 2. Partial sums and means as convolutions *)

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
    - rewrite sum_range_succ_r, IH.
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
      { apply path_forall. intros t. rewrite sum_range_succ_r. ring_paths. }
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
    rewrite (sum_range_congr_R _ _ (fun k => fourier_partial_circle k x)).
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

(** * 3. The mean is a trigonometric polynomial *)

Definition pad_coef (a : nat -> R) (M n : nat) : R
  := match dec (n < M)%nat with
     | inl _ => a n
     | inr _ => 0
     end.

Lemma pad_coef_lt (a : nat -> R) (M n : nat) (l : (n < M)%nat) : pad_coef a M n = a n.
Proof.
  unfold pad_coef. destruct (dec (n < M)%nat) as [_ | k]; [reflexivity | exact (Empty_rec (k l))].
Qed.

Lemma pad_coef_ge (a : nat -> R) (M n : nat) (l : (M <= n)%nat) : pad_coef a M n = 0.
Proof.
  unfold pad_coef. destruct (dec (n < M)%nat) as [k | _]; [| reflexivity].
  exact (Empty_rec (lt_irrefl n (leq_trans k l))).
Qed.

Lemma pad_coef_sum (a t : nat -> R) (M K : nat) (hK : (K <= M)%nat)
  : sum_range (fun n => pad_coef a M n * t n) K = sum_range (fun n => a n * t n) K.
Proof.
  induction K as [| K IH]; [reflexivity |].
  rewrite !sum_range_succ_r, (IH (leq_trans (leq_succ_r (leq_refl K)) hK)), (pad_coef_lt a M K hK).
  reflexivity.
Qed.

Section Polynomial.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma sum_partial_trig (f : R -> R) (N : nat)
    : {a : nat -> R & forall x, sum_range (fun k => fourier_partial f k x) (S N)
         = sum_range (fun n => a n * trig n x) (S (N + N))%nat}.
  Proof.
    induction N as [| N [a IH]].
    - exists (fourier_coef f). intros x.
      change (0 + (0 + fourier_coef f 0 * trig 0 x) = 0 + fourier_coef f 0 * trig 0 x).
      ring_paths.
    - exists (fun n => pad_coef a (S (N + N))%nat n + fourier_coef f n). intros x.
      rewrite sum_range_succ_r, IH.
      unfold fourier_partial at 1.
      change (S (S N + S N))%nat with (S (S (N + S N)))%nat. rewrite nat_add_succ_r.
      assert (e : (fun n => (pad_coef a (S (N + N))%nat n + fourier_coef f n) * trig n x)
                  = (fun n => pad_coef a (S (N + N))%nat n * trig n x
                              + fourier_coef f n * trig n x)).
      { apply path_forall. intros n. ring_paths. }
      rewrite e, sum_range_plus. apply (ap (fun u => u + _)).
      rewrite (sum_range_succ_r (fun n => pad_coef a (S (N + N))%nat n * trig n x) (S (S (N + N)))),
        (sum_range_succ_r (fun n => pad_coef a (S (N + N))%nat n * trig n x) (S (N + N))),
        (pad_coef_sum a (fun n => trig n x) _ _ (leq_refl _)),
        (pad_coef_ge a _ (S (N + N))%nat (leq_refl _)),
        (pad_coef_ge a _ (S (S (N + N)))%nat (leq_succ_r (leq_refl _))).
      ring_paths.
  Qed.

  Theorem fejer_mean_trig (f : R -> R) (N : nat)
    : {a : nat -> R & forall x, fejer_mean f N x
         = sum_range (fun n => a n * trig n x) (S (N + N))%nat}.
  Proof.
    destruct (sum_partial_trig f N) as [a e].
    exists (fun n => / INR (S N) * a n). intros x.
    unfold fejer_mean. rewrite (e x), sum_range_mult_l.
    apply sum_range_congr_R. intros n. ring_paths.
  Qed.

End Polynomial.

(** * 4. Examples *)

Example pad_coef_at (a : nat -> R) : pad_coef a 1%nat 0%nat = a 0%nat := idpath.

Example pad_coef_beyond (a : nat -> R) : pad_coef a 1%nat 1%nat = 0 := idpath.

Section Examples.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (f : R -> R) (x : R).

  Example fourier_partial_zero_at
    : fourier_partial f 0%nat x = 0 + fourier_coef f 0%nat * trig 0%nat x := idpath.

  Example fejer_mean_zero_at
    : fejer_mean f 0%nat x = / INR 1%nat * (0 + fourier_partial f 0%nat x) := idpath.

End Examples.
